import Conjectures.Tfc.Tf044.Confine
import Conjectures.Tfc.Tf044.Ground

open MeasureTheory Set TfcTf000 TF45
open Tf042Selection.Selection033 (maxer)
open Dot042 (offset)
namespace TF44
variable {N : ℕ} {m : ℝ} {f : Profile N} {g : ℝ → ℝ}

private theorem logInt (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) :
    Integrable (fun x => Real.log ‖x‖*f x^2) volume := by
  let _ : NeZero N := ⟨by omega⟩
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast hn
  let d := (N:ℝ)*(2-m)/m
  have hd : 0 < d := div_pos (mul_pos hn0 (sub_pos.mpr hu)) (zero_lt_one.trans hm)
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  have hpos : ∀ᵐ x ∂volume, 0 < f x := hS.mono fun x hx => hs x hx
  obtain ⟨c,C,hc,_,hb⟩ := uniformGrowth (N:=N) hm hu 0 1 one_pos
  have hb' := hb hg he hf.1.2.2.1 (radialPos hg he hpos)
  have hmeas : AEStronglyMeasurable (fun x => Real.log ‖x‖*f x^2) volume :=
    measurable_norm.log.aestronglyMeasurable.mul (hf.1.1.pow_const 2).aestronglyMeasurable
  have hi : IntegrableOn (fun x => Real.log ‖x‖*f x^2) (Metric.ball (0:Space N) 1) volume := by
    refine integrableOn_ball_of_norm_le_rpow (by simpa using hn)
      (C:=2*g 0^2) (α:=1/2) (by simp only [finrank_euclideanSpace_fin]; linarith [show (1:ℝ) ≤ N by exact_mod_cast hn]) ?_ hmeas
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae he,
      ae_restrict_of_ae hpos] with x hx ex px
    have hr : ‖x‖ ≤ 1 := le_of_lt (by simpa using hx)
    have he' := Real.log_le_rpow_div (inv_nonneg.mpr (norm_nonneg x)) (by norm_num : (0:ℝ)<1/2)
    rw [Real.log_inv,Real.inv_rpow (norm_nonneg _),←Real.rpow_neg (norm_nonneg _)] at he'
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hr),
      abs_of_nonneg (sq_nonneg (f x))]
    have hl : f x ≤ g 0 := ex.trans_le (hg (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x))
    refine (mul_le_mul he' (pow_le_pow_left₀ px.le hl 2) (sq_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have im : Integrable (fun x => |f x|^m) volume := by
    by_contra h
    exact one_ne_zero (hf.1.2.2.1.symm.trans (integral_undef h))
  have i2 : Integrable (fun x => f x^2) volume := by
    by_contra h
    have hh := hf.1.2.2.2
    simp only [sq_abs] at hh
    exact one_ne_zero (hh.symm.trans (integral_undef h))
  have hfar : IntegrableOn (fun x => Real.log ‖x‖*f x^2) (Metric.ball (0:Space N) 1)ᶜ volume := by
    refine ((im.add (i2.const_mul C)).div_const (c*d)).integrableOn.mono'
      hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,ae_restrict_of_ae he,
      ae_restrict_of_ae hpos] with x hx ex px
    have hr : 1 ≤ ‖x‖ := by simpa using hx
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (Real.log_nonneg hr) (sq_nonneg (f x))),abs_of_pos px]
    rw [le_div_iff₀ (mul_pos hc hd)]
    have hh := hb' ‖x‖ (norm_nonneg _)
    rw [← ex,zero_add,one_mul] at hh
    have hl : c*(Real.log ‖x‖ * d) ≤ (f x)^(m-2)+C := by
      have hle := (le_div_iff₀ hd).mp (Real.log_le_rpow_div (norm_nonneg x) hd)
      have hl' := mul_le_mul_of_nonneg_left (hle.trans (Real.rpow_le_rpow (norm_nonneg _)
        (by linarith : ‖x‖ ≤ 1+‖x‖) hd.le)) hc.le
      exact hl'.trans (sub_le_iff_le_add.mp hh)
    have hy := mul_le_mul_of_nonneg_right hl (sq_nonneg (f x))
    have eq : (f x)^(m-2)*f x^2 = (f x)^m := by
      rw [←Real.rpow_two,←Real.rpow_add px,sub_add_cancel]
    rw [add_mul,eq] at hy
    exact le_trans (le_of_eq (by ring)) hy
  simpa only [union_compl_self,integrableOn_univ] using hi.union hfar

theorem reference (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) :
    Measurable (fun t => Real.exp ((N:ℝ)/2*t)*g (Real.exp t)) ∧
    pull N (fun t => Real.exp ((N:ℝ)/2*t)*g (Real.exp t)) =ᵐ[volume] f ∧
    Integrable (fun x => Real.log ‖x‖*f x^2) volume := by
  let _ : NeZero N := ⟨by omega⟩
  have ha : Antitone (fun t => g (Real.exp t)) := fun x y xy =>
    hg (Real.exp_pos x).le (Real.exp_pos y).le (Real.exp_le_exp.mpr xy)
  refine ⟨(measurable_const.mul measurable_id).exp.mul ha.measurable,?_,logInt hn hm hu hf hg he⟩
  filter_upwards [volume.ae_ne (0:Space N),he] with x hx ex
  have hp := norm_pos_iff.mpr hx
  simp only [pull,pot,ex,Real.exp_log hp,Real.rpow_neg hp.le,Real.rpow_def_of_pos hp,
    mul_comm ((N:ℝ)/2) (Real.log ‖x‖),inv_mul_cancel_left₀ (Real.exp_pos _).ne']

end TF44
