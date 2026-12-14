import Conjectures.Tfc.Tf022Part01.ClippedHolder
import Conjectures.Tfc.Tf022Part01.UniformConvolution
open TfcTf000 SmallSetInteraction PotentialRegularity HardCap MeasureTheory
namespace CriticalScale
theorem capped_critical_rows {N : ℕ} (hn : 1≤N) {α : ℝ} (ha : 0<α) (han : α<N)
    (f : Profile N) (hf : ∀ x, |f x|≤1)
    (hm : MemLp f (ENNReal.ofReal (2*(N:ℝ)/((N:ℝ)+α))) (lebesgue N)) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*f y) (lebesgue N) := by
  let t := 2*(N:ℝ)/((N:ℝ)-α)
  let r := 2*(N:ℝ)/((N:ℝ)+α)
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hminus := sub_pos.mpr han
  have hplus := add_pos hn' ha
  have ht : 1<t := by dsimp [t]; rw [lt_div_iff₀ hminus]; linarith
  have hr : 1<r := by dsimp [r]; rw [lt_div_iff₀ hplus]; linarith
  have hh : 1/t+1/r=1 := by dsimp [t,r]; field_simp; ring
  have hfar : (N:ℝ)<((N:ℝ)-α)*t := by dsimp [t]; field_simp; nlinarith
  have hF := (explicit_convolution_bound ht hr hh (rieszFarKernel_memLp hn ha han (zero_lt_one.trans ht) hfar) hm x).1
  have hnK : MemLp (rieszNearKernel N α) 1 (lebesgue N) := by
    simpa using rieszNearKernel_memLp hn ha han (show (0:ℝ)<1 by norm_num) (by simpa using sub_lt_self (N:ℝ) ha)
  have htrans := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hnear : Integrable (fun y => rieszNearKernel N α (x-y)) (lebesgue N) :=
    memLp_one_iff_integrable.mp (hnK.comp_measurePreserving htrans)
  have hnear' : Integrable (fun y => rieszNearKernel N α (x-y)*f y) (lebesgue N) := by
    apply hnear.norm.mono' (hnear.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    apply ae_of_all
    intro y
    change ‖rieszNearKernel N α (x-y)*f y‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hf y)
  simp only [rieszKernel_eq_near_add_far,add_mul]
  exact hnear'.add hF
end CriticalScale
