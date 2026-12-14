import Conjectures.Tfc.Tf044.Weights
import Conjectures.Tfc.Tf044.Confine
import Conjectures.Tfc.Tf044.Defs
import Conjectures.Tfc.Tf044.Prior45Tangent

noncomputable section
open MeasureTheory Real TfcTf000 AlphaZero CriticalProfile Filter Set Topology TF45
open Tf042Selection.Selection033 (maxer)
open Dot042 (offset)
namespace TF44
variable {N : ℕ} {m C A : ℝ} {f h : Profile N} {g v : ℝ → ℝ}

-- Lᵐ part of Tf045.Tangent.jacDomain, prior to any hypothesis on the near form.
private theorem lmPart (hm : 1 < m) (hu : m < 2) (hf : Dot042.Domain m f)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hh : MemLp h 2 volume)
    (hi : Integrable (fun x => f x^(m-2)*h x^2) volume) : MemLp h (ENNReal.ofReal m) volume := by
  have hm0 := zero_lt_one.trans hm
  apply (integrable_norm_rpow_iff hh.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hm0).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal hm0.le]
  have hf' : Integrable (fun x => |f x|^m) volume := finite_power_integrable hm0 hf.lm
  apply (hf'.add hi).mono' (hh.aemeasurable.norm.pow_const m).aestronglyMeasurable
  filter_upwards [hp] with x hx
  simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) m),
    abs_of_pos hx]
  rcases le_or_gt |h x| (f x) with hle|hlt
  · exact (rpow_le_rpow (abs_nonneg _) hle hm0.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hy := hx.trans hlt
  apply le_add_of_nonneg_of_le (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hx hlt.le (sub_nonpos.mpr hu.le)) (sq_nonneg _))
  rw [rpow_sub hy,rpow_two,sq_abs]
  exact le_of_eq (div_mul_cancel₀ _ (sq_pos_of_ne_zero (abs_pos.mp hy)).ne').symm


private theorem combine {X : Type} [MeasureSpace X]
    (u w z : X → ℝ) (hu : Integrable u volume) (hw : Integrable w volume)
    (hz : Integrable z volume) (A : ℝ) :
    (∫ x, A*u x - 2*w x + 2*z x) = A*(∫ x,u x)-2*(∫ x,w x)+2*(∫ x,z x) := by
  rw [integral_add (f:=fun x => A*u x - 2*w x) ((hu.const_mul A).sub (hw.const_mul 2)) (hz.const_mul 2),
      integral_sub (hu.const_mul A) (hw.const_mul 2)]
  simp only [integral_const_mul]

theorem costPull (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x = g ‖x‖) (hv : Measurable v)
    (hd : Dom ((N:ℝ)/2) (confining m N g A (criticalForm f-lam N m)) C v) :
    let h := pull N v
    MemLp h 2 volume ∧ MemLp h (ENNReal.ofReal m) volume ∧
    Integrable (fun x => Real.log ‖x‖*h x^2) volume ∧
    (∃ ε : ℝ, 0 < ε ∧ Integrable (fun x => ‖x‖^ε*h x^2) volume) ∧
    Integrable (fun x => jac m f x*h x^2) volume ∧
    sphereCoefficient N*(∫ t, confining m N g A (criticalForm f-lam N m) t*v t^2) =
      A*massL2 h-2*(∫ x,Real.log ‖x‖*h x^2)+2*(∫ x,jac m f x*h x^2) := by
  intro h
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨_,hS,hp,_⟩ := noPlateau hn hm hu hf
  have hp' : ∀ᵐ x ∂volume, 0 < f x := hS.mono hp
  have ho := (volume : Measure (Space N)).ae_ne 0
  obtain ⟨ht,hg',ε,hε,hE⟩ := costs hn hm hu hf hg he A (criticalForm f-lam N m) hd.1 hd.2.2
  have hh : MemLp h 2 volume := (pullMem hn hv).mp hd.1
  have hi : Integrable (fun x => Real.log ‖x‖*h x^2) volume :=
    (weight hn hv (F:=fun t => t) measurable_id).1.mp ht
  have ha : Antitone (fun t => g (Real.exp t)) := fun x y xy =>
    hg (Real.exp_pos x).le (Real.exp_pos y).le (Real.exp_le_exp.mpr xy)
  have hw : Integrable (fun x => f x^(m-2)*h x^2) volume := by
    apply ((weight hn hv (F:=fun t => g (Real.exp t)^(m-2))
      (ha.measurable.pow_const _)).1.mp hg').congr
    filter_upwards [he,ho] with x hx hx'
    rw [Real.exp_log (norm_pos_iff.mpr hx'),hx]
  have hj := jacInt hh hw
  refine ⟨hh,lmPart hm hu (Dot042.domain_max hn (zero_lt_one.trans hm) hu hf).2 hp' hh hw,
    hi,⟨ε,hε,?_⟩,hj,?_⟩
  · apply ((weight hn hv (F:=fun t => Real.exp (ε*t)) (by fun_prop)).1.mp hE).congr
    filter_upwards [ho] with x hx
    rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hx),mul_comm ε]
  · have hh' : massL2 h = ∫ x,h x^2 := by simp only [massL2,lebesgue,sq_abs]
    rw [←(weight hn hv (meas m N hg A (criticalForm f-lam N m))).2,hh',
      ←combine _ _ _ hh.integrable_sq hi hj A]
    apply integral_congr_ae
    filter_upwards [he,ho] with x hx hx'
    unfold confining jac lam
    rw [Real.exp_log (norm_pos_iff.mpr hx'),hx]
    unfold h
    ring
end TF44
