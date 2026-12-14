import Conjectures.Tfc.Tf044.Reference
import Conjectures.Tfc.Tf044.Weights
import Conjectures.Tfc.Tf044.Prior45Tangent

open MeasureTheory Set TfcTf000 TF45
open Tf042Selection.Selection033 (maxer)
open Dot042 (offset)
namespace TF44
variable {N : ℕ} {m : ℝ} {f : Profile N} {g : ℝ → ℝ}

theorem refCost (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (A μ C : ℝ) :
    let v := fun t => Real.exp ((N:ℝ)/2*t)*g (Real.exp t)
    Integrable (fun t => (confining m N g A μ t+C)*v t^2) volume := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨hv,hpull,hlog⟩ := reference hn hm hu hf hg he
  have im : Integrable (fun x => |f x|^m) volume := by
    by_contra h
    exact one_ne_zero (hf.1.2.2.1.symm.trans (integral_undef h))
  have i2 : Integrable (fun x => f x^2) volume := by
    by_contra h
    have hh := hf.1.2.2.2
    simp only [sq_abs] at hh
    exact one_ne_zero (hh.symm.trans (integral_undef h))
  obtain ⟨_,hS,hs,_⟩ := noPlateau hn hm hu hf
  let L := 2*(m/((N:ℝ)*(2-m)))*(m-1)
  apply (weight hn hv ((meas m N hg A μ).add_const C)).1.mpr
  apply (((i2.const_mul (A+2*μ+C)).sub (hlog.const_mul 2)).add (im.const_mul L)).congr
  filter_upwards [volume.ae_ne (0:Space N),hpull,he,hS] with x hx hpx ex sx
  have px := hs x sx
  simp only [Pi.add_apply,Pi.sub_apply,confining,hpx,Real.exp_log (norm_pos_iff.mpr hx),
    ← ex,abs_of_pos px]
  have eq : (f x)^(m-2)*f x^2 = (f x)^m := by
    rw [←Real.rpow_two,←Real.rpow_add px,sub_add_cancel]
  unfold L
  rw [← eq]
  ring

end TF44
