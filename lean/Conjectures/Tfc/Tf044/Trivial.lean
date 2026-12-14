import Conjectures.Tfc.Tf044.RefDomain
import Conjectures.Tfc.Tf044.CostPull
import Conjectures.Tfc.Tf044.Negative
import Conjectures.Tfc.Tf044.Kernel
noncomputable section
open MeasureTheory TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Filter Set Topology
open scoped ENNReal
namespace TF44
variable {N : ℕ} {m α : ℝ} {f h : Profile N} {v : ℝ → ℝ}

open TF45
open Dot042 (offset)
open Tf042Selection.Selection033 (maxer)
variable {g : ℝ → ℝ} {C : ℝ}

lemma transport (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖) (hv : Measurable v)
    (hd : Dom ((N:ℝ)/2) (V m f g) C v) (hh : pull N v =ᵐ[volume] h) :
    FiniteNearForm h ∧ Integrable (fun x=>jac m f x*h x^2) volume ∧
      excess m f h = sphereCoefficient N/2 * form ((N:ℝ)/2) (V m f g) v := by
  unfold V at hd ⊢
  obtain ⟨hl,hf',hi,⟨ε,hp,he'⟩,hj,eq⟩ := costPull hn hm hu hf hg he hv hd
  obtain ⟨ht,et⟩ := formOfKinetic hn (zero_lt_one.trans hm) hu hv hd.1 hf' hl hi hp he' hd.2.1
  have ej : (fun x=>jac m f x*pull N v x^2) =ᵐ[volume] (fun x=>jac m f x*h x^2) := by
    filter_upwards [hh] with x hx
    rw [hx]
  refine ⟨(finiteNearForm_congr_ae hh).mp ht, hj.congr ej,?_⟩
  unfold excess form
  rw [← integral_congr_ae ej,← criticalForm_congr_ae hh,et]
  unfold part base
  linarith only [eq]

lemma trivialKernel (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2)
    (hf : maxer (offset N) m f) (hg : AntitoneOn g (Ici 0))
    (he : ∀ᵐ x ∂volume, f x=g ‖x‖)
    (hd : Dom ((N:ℝ)/2) (V m f g) C v)
    (hk : ∀ w,Dom ((N:ℝ)/2) (V m f g) C w →
      form ((N:ℝ)/2) (V m f g) (fun t=>v t+w t) =
      form ((N:ℝ)/2) (V m f g) (fun t=>v t-w t)) : v =ᵐ[volume] 0 := by
  obtain ⟨u,mu,eu,du,ku⟩ := measKernel hd hk
  obtain ⟨w,mw,ew,dw⟩ := refDomain hn hm hu hf hg he C
  have ef := (transport hn hm hu hf hg he mw dw ew).2.2
  refine eu.trans (pullZero hn mu ?_)
  apply negative hn hm hu hf ((pullMem hn mu).mp du.1)
    ⟨fun r => r^(-((N:ℝ)/2))*u (Real.log r), .of_forall fun _ => rfl⟩
  intro b d
  have hn0 : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨dz,ez⟩ := kernelShift (half_pos hn0) du ku dw b
  have eq : pull N (fun t=>u t+b*w t) =ᵐ[volume] d := by
    filter_upwards [ew] with x hx
    unfold d
    rw [←hx]
    unfold pull
    ring
  obtain ⟨ht,hj,et⟩ := transport (v:=fun t=>u t+b*w t) hn hm hu hf hg he (mu.add (measurable_const.mul mw)) dz eq
  refine ⟨ht,hj,?_⟩
  rw [et,ez,ef]
  ring
end TF44
