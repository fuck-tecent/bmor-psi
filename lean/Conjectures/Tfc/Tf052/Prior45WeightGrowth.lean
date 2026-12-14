import Conjectures.Tfc.Tf052.Prior45Radial
import Conjectures.Tfc.Tf039.AlphaZeroCorrelation
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

open Metric
theorem radialPos [NeZero N] {f : Profile N} {F : ℝ → ℝ}
    (hf : AntitoneOn F (Ici 0)) (he : ∀ᵐ x ∂volume, f x=F ‖x‖)
    (hp : ∀ᵐ x ∂volume, 0<f x) (r : ℝ) (hr : 0≤r) : 0<F r := by
    obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (by linarith : 0≤r+1)
    have hx' : r<‖x‖ := by linarith
    obtain ⟨y,⟨hy,ey⟩,py⟩ := (Measure.dense_of_ae (hp.and he)).exists_mem_open
      (U:={y : Space N | r<‖y‖}) (isOpen_lt continuous_const continuous_norm) ⟨x,hx'⟩
    exact lt_of_lt_of_le (hy.trans_eq ey) (hf hr (norm_nonneg y) (le_of_lt py))

theorem uniformGrowth [NeZero N] (hm : 1 < m) (hm' : m<2) (μ L : ℝ) (hL : 0<L) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ {f : Profile N} {F : ℝ → ℝ}, AntitoneOn F (Ici 0) →
      (∀ᵐ x ∂volume, f x=F ‖x‖) → (∫ x, |f x|^m)=1 → (∀ r, 0≤r → 0<F r) →
      ∀ r : ℝ, 0≤r → c*(1+r)^((N:ℝ)*(2-m)/m)-C ≤ μ+L*(F r)^(m-2) := by
  let b := volume.real (ball (0:Space N) 1)
  have hv : 0 < b := ENNReal.toReal_pos
    (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hm0 : 0 < m := zero_lt_one.trans hm
  let k := (2-m)/m
  let d := (N:ℝ)*(2-m)/m
  have hk : 0<k := div_pos (sub_pos.mpr hm') hm0
  have hd : 0≤d := by unfold d; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hm0.le
  have hd' : d = (N:ℝ)*k := by unfold d k; ring
  let c := L*b^k/(2:ℝ)^d
  have hc : 0<c := by unfold c; positivity
  refine ⟨c,|μ| + c*(2:ℝ)^d,hc,by positivity,?_⟩
  intro f F hf he hi hp
  have hb (r : ℝ) (hr : 0<r) : r^(N:ℝ)*b*(F r)^m ≤ 1 := by
    have vs : volume.real (ball (0:Space N) r) = r^(N:ℝ)*b := by
      rw [measureReal_def,Measure.addHaar_ball volume _ hr.le,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace_fin,Real.rpow_natCast]
      rfl
    have hfi : Integrable (fun x => |f x|^m) volume := by
      by_contra h; exact one_ne_zero (hi.symm.trans (integral_undef h))
    rw [← vs,← smul_eq_mul,← setIntegral_const,← hi]
    refine (integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) hfi.integrableOn ?_).trans
      (setIntegral_le_integral hfi (.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _))
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae he] with x hx ex
    have hx' : ‖x‖ < r := by simpa [Metric.mem_ball] using hx
    rw [ex,abs_of_pos (hp _ (norm_nonneg _))]
    exact Real.rpow_le_rpow (hp _ hr.le).le (hf (norm_nonneg _) hr.le hx'.le) hm0.le
  intro r hr
  have hp' := hp r hr
  rcases le_total r 1 with h|h
  · have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by linarith : 0≤1+r) (by linarith : 1+r≤2) hd) hc.le
    linarith [neg_le_abs μ,mul_pos hL (Real.rpow_pos_of_pos hp' (m-2))]
  have hr' := one_pos.trans_le h
  have le : r^d*b^k ≤ F r^(m-2) := by
    rw [show m-2= -(m*k) by unfold k; field_simp; ring,Real.rpow_neg hp'.le,
      Real.rpow_mul hp'.le,← one_div,le_div_iff₀ (by positivity),hd',Real.rpow_mul hr]
    have key := Real.rpow_le_rpow (by positivity) (hb r hr') hk.le
    rwa [Real.one_rpow,Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hv.le] at key
  have le' : c*(1+r)^d ≤ L*(F r)^(m-2) := by
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith : 0≤1+r)
      (by linarith : 1+r≤2*r) hd) hc.le).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr]
    unfold c
    rw [← mul_assoc,div_mul_cancel₀ _ (by positivity),mul_assoc,mul_comm (b^k)]
    exact mul_le_mul_of_nonneg_left le hL.le
  linarith [neg_le_abs μ,mul_pos hc (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) d)]
end TF45
