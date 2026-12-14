import Conjectures.Tfc.Tf022Part01.InteriorError
import Conjectures.Tfc.Tf022Part01.RadialSandwich
open TfcTf000 MeasureTheory Filter Set Topology
namespace CriticalScale
theorem interior_error {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hp : 2<a.p) {R : ℝ} (hR : 0<R)
    (hcenter : v 0=essSup v (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖)
    (hpos : ∀ x, ‖x‖<R → 0<v x) (hzero : ∀ x, R≤‖x‖ → v x=0)
    (hfloor : ∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q≤v x) :
    let M := essSup v (lebesgue a.N)
    let l := M^((a.q-2*a.p)/a.alpha)
    let w := fun x => v (l • x)/M
    Continuous (potential a w) → ∀ x, ‖x‖<R/l → (w x)^(a.q-a.p)≤potential a w x ∧
      potential a w x≤(w x)^(a.q-a.p)+interiorError M a.p a.q := by
  intro M l w hV
  have hM : 0<M := (peak_ae_bound hv).2
  have hl : 0<l := Real.rpow_pos_of_pos hM _
  have hnn x : 0≤v x := by
    by_cases h : ‖x‖<R
    · exact (hpos x h).le
    · rw [hzero x (le_of_not_gt h)]
  have hm {x y : Space a.N} (h : ‖x‖≤‖y‖) : v y≤v x := by
    obtain ⟨f,hf,hv'⟩ := hrad
    rw [hv' x,hv' y]; exact hf (norm_nonneg _) (norm_nonneg _) h
  have ha := hv.isAdmissible.q_gt_p
  refine radial_sandwich ?_ ?_ hV ?_
  · intro x y h
    apply Real.rpow_le_rpow (div_nonneg (hnn _) hM.le) _ (sub_nonneg.mpr ha.le)
    apply div_le_div_of_nonneg_right _ hM.le
    apply hm
    simpa only [norm_smul] using mul_le_mul_of_nonneg_left h (norm_nonneg l)
  · have hvc := center_continuity hv hcenter hrad
    have hwc : ContinuousAt w 0 := by
      apply ContinuousAt.div_const
      apply ContinuousAt.comp (g:=v) (by simpa only [smul_zero] using hvc)
      exact (continuous_const_smul l).continuousAt
    exact hwc.rpow_const (Or.inr (sub_nonneg.mpr ha.le))
  · filter_upwards [interior_error_ae hv hp hM hfloor] with x hx
    intro hi
    obtain ⟨h₁,h₂⟩ := hx hi
    exact ⟨sub_nonneg.mp h₁,by linarith⟩
end CriticalScale
