import Conjectures.Tfc.Route256.RadialMinimum
import Conjectures.Tfc.Tf000.RestorationConsumer
open MeasureTheory Filter Set TfcRoute251 TfcTf000 RedRadius
open scoped Topology
namespace GroundTilt
noncomputable def radialFn (f : ℝ → ℝ) (x : X3) := f ‖x‖
def radialGood (f : ℝ → ℝ) := Measurable f ∧ AntitoneOn f (Ioi 0) ∧ ∀ r, 0 < r → 0 ≤ f r
noncomputable def quotient (C D : ℝ) := C/4 * (9*C/(4*D))^3
theorem restore_profile {f : ℝ → ℝ} (hf : radialGood f) (hm : AdmissibleFunction params (radialFn f))
    (hp : 0 < TfcRoute251.DFun (radialFn f)) :
    ∃ k, radialGood k ∧ admissibleFun (radialFn k) ∧ TfcRoute251.EFun (radialFn k) =
      quotient (TfcRoute251.CFun (radialFn f)) (TfcRoute251.DFun (radialFn f)) := by
  let u := radialFn f
  have hn : NonzeroAE u := by
    intro hz
    have he : TfcRoute251.DFun u = 0 := by
      unfold TfcRoute251.DFun
      calc _ = ∫ _ : X3, (0:ℝ) := integral_congr_ae (by filter_upwards [hz] with x hx; change u x = 0 at hx; simp [hx])
           _ = 0 := by simp
    exact hp.ne' he
  have hc := hm.localEnergy_pos params_ok hn
  let t := originalRestoringScale params u
  have ht : 0 < t := originalRestoringScale_pos params_ok u hc hp
  let k (r : ℝ) := f (t⁻¹*r)
  have eq : radialFn k = TfcTf000.dilate t u := by
    funext x
    change f (t⁻¹*‖x‖) = f ‖t⁻¹ • x‖
    rw [norm_smul_of_nonneg (inv_pos.mpr ht).le]
  refine ⟨k,⟨hf.1.comp (measurable_const.mul measurable_id),?_,?_⟩,?_,?_⟩
  · intro a ha b hb hab
    exact hf.2.1 (mul_pos (inv_pos.mpr ht) ha) (mul_pos (inv_pos.mpr ht) hb) (mul_le_mul_of_nonneg_left hab (inv_pos.mpr ht).le)
  · intro r hr
    exact hf.2.2 _ (mul_pos (inv_pos.mpr ht) hr)
  · rw [eq]
    exact (admissible_iff _).mp (original_restoration_competitor params_ok u hm hn hc hp)
  · rw [eq]
    change energy params (TfcTf000.dilate (originalRestoringScale params u) u) = _
    rw [original_restoration_energy params_ok u hc hp]
    change (1:ℝ)/(3+1)*TfcRoute251.CFun u *
      ((2*(3/2)*3*TfcRoute251.CFun u)/((3+1)*TfcRoute251.DFun u))^((3:ℝ)/1) = quotient _ _
    unfold quotient
    norm_num
    ring
end GroundTilt
