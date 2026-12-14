import Conjectures.Tfc.Route256.BandLift
namespace GroundTilt
open TfcRoute251 Set MeasureTheory
theorem ground_band {u : X3 → ℝ} (hu : groundFun u) (hd : decFun 0 u)
    (W : Field) (he : embedFun u W) (t : I) :
    0 ≤ W t ∧ vI t * W t ≤ 3 ∧ (1-vI t)*W t ≤ 12/25 := by
  let S : Set I := {t | 0 ≤ W t ∧ vI t * W t ≤ 3 ∧ (1-vI t)*W t ≤ 12/25}
  have hv : Continuous vI := by unfold vI; fun_prop
  have hs : IsClosed S := (isClosed_le continuous_const W.continuous).inter
    ((isClosed_le (hv.mul W.continuous) continuous_const).inter
      (isClosed_le ((continuous_const.sub hv).mul W.continuous) continuous_const))
  have hpre : IsClosed (tpFun ⁻¹' S) := hs.preimage Route254Helpers.continuous_tpFun
  have hb := (ground_physical_band hu hd)
  obtain ⟨_,_,_,_,hb,_⟩ := hb
  have ha : ∀ᵐ x ∂volume, x ∈ tpFun ⁻¹' S := by
    filter_upwards [he] with x ex
    obtain ⟨hn,h3,h48⟩ := hb x
    rw [ex] at hn h3 h48
    have hpos : 0 < vfFun x := (vfFun_eq_vFun x).symm ▸ vFun_pos x
    have hvx : 1 - vfFun x = ‖x‖ ^ 2 / 100 * vfFun x := by
      unfold vfFun
      field_simp [show (1:ℝ)+‖x‖^2/100 ≠ 0 by positivity]
      <;> ring
    change 0 ≤ W (tpFun x) ∧ vI (tpFun x) * W (tpFun x) ≤ 3 ∧ _ ≤ _
    rw [v_tp]
    refine ⟨nonneg_of_mul_nonneg_right hn hpos,h3,?_⟩
    change (1-vfFun x)*W (tpFun x) ≤ 12/25
    rw [hvx]
    linarith only [show (‖x‖^2/100*vfFun x)*W (tpFun x) = (‖x‖^2*(vfFun x*W (tpFun x)))/100 by ring,h48]
  have hall : tpFun ⁻¹' S = univ := (hpre.ae_eq_univ_iff_eq (μ := volume)).mp (ae_eq_univ.mpr ha)
  exact tp_closed hs (fun x => (show x ∈ tpFun ⁻¹' S by rw [hall]; trivial)) t
end GroundTilt
