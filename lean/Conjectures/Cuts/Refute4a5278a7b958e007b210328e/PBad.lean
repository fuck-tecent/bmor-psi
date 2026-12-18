import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PJoint
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.StripLog

open MeasureTheory Set
noncomputable section

namespace Shift18

theorem bad_cap {L δ R R' : ℝ} (hL : 0 < L) (hd : 0 < δ) (hr : 0 < R) (hr' : 0 < R')
    {E : Set ℂ} (he : MeasurableSet E)
    (hb : (volume (D L ∩ E)).toReal ≤ (δ/(2*(R+R')))/L)
    {f g : ℝ → ℂ → ℂ} (hi : Integrable (alog f) (law L))
    (hj : Integrable (alog g) (law L)) (hf : ∀ z ∈ D L, ‖proj f z‖ ≤ R)
    (hg : ∀ z ∈ D L, ‖proj g z‖ ≤ R')
    (hgood : ∀ z ∈ D L, z ∉ E → ‖proj f z - proj g z‖ ≤ δ/112) :
    (∫ z in D L, ‖proj f z - proj g z‖) ≤ δ/L := by
  have hm : MeasurableSet (D L) :=
    ((isClosed_le Complex.continuous_re.abs continuous_const).inter
      (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet
  have hfin : volume (D L) ≠ ⊤ := by
    intro h
    have hh := D_vol hL
    rw [Measure.real, h, ENNReal.toReal_top] at hh
    exact (ne_of_gt (by positivity : 0 < 56/L)) hh.symm
  let W := E.indicator (fun _ : ℂ => R+R')
  have hconst : IntegrableOn (fun _ : ℂ => δ/112) (D L) :=
    integrableOn_const hfin
  have hW : IntegrableOn W (D L) := (integrableOn_const (C := R+R') hfin).indicator he
  have hbgood : ∀ z ∈ D L, ‖proj f z - proj g z‖ ≤ δ/112 + W z := by
    intro z hz
    by_cases hzE : z ∈ E
    · rw [show W z = R+R' from indicator_of_mem hzE _]
      exact (norm_sub_le _ _).trans ((add_le_add (hf z hz) (hg z hz)).trans
        (le_add_of_nonneg_left (by positivity)))
    · simpa [W, hzE] using hgood z hz hzE
  have hI : IntegrableOn (fun z => ‖proj f z - proj g z‖) (D L) :=
    ((proj_int hi).sub (proj_int hj)).norm
  calc
    _ ≤ ∫ z in D L, (δ/112 + W z) := by
      refine integral_mono_ae hI (hconst.add hW) ?_
      filter_upwards [ae_restrict_mem hm] with z hz using hbgood z hz
    _ = 56/L*(δ/112) + volume.real (D L ∩ E)*(R+R') := by
      rw [integral_add hconst hW, setIntegral_const, smul_eq_mul, D_vol hL]
      unfold W
      rw [integral_indicator he, Measure.restrict_restrict he, inter_comm,
        setIntegral_const, smul_eq_mul]
    _ ≤ 56/L*(δ/112) + ((δ/(2*(R+R')))/L)*(R+R') := add_le_add_right (mul_le_mul_of_nonneg_right hb (add_nonneg hr.le hr'.le)) _
    _ = _ := by field_simp; ring

end Shift18
