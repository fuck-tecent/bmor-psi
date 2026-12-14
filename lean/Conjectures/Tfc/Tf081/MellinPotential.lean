import Conjectures.Tfc.Tf081.MellinLift
import Conjectures.Tfc.Tf081.MellinKinetic

open MeasureTheory Real TfcTf000 TF082Q
open Tf086LocalProof.TF086compact (ν ampl_sq polar3)
noncomputable section
/- Mellin transport as in Tf080, now for the index k * e^2. -/
namespace TF081

lemma mellin_potential (k e t Q m : ℝ) (f g : X → ℝ) (F G : ℝ → ℝ)
    (hf : ∀ᵐ x, f x = F ‖x‖) (hg : ∀ᵐ x, g x = G ‖x‖)
    (hs : Integrable (fun x => sec k e t (f x) (g x)*(f x-g x)^2) volume)
    (hi : MemLp (liftM (k*e^2) (fun r => F r-G r)) 2 volume) :
    let H := liftM (k*e^2) (fun r => F r-G r)
    let V := fun s => pot k e t Q m s (F (exp s)) (G (exp s))
    Integrable (fun s => V s*H s^2) volume ∧
      (∫ s,V s*H s^2) = (2*Q*(∫ x, sec k e t (f x) (g x)*(f x-g x)^2) -
        2*m*(∫ s,H s^2))/(k*e^2) := by
  intro H V
  let P := fun r => sec k e t (F r) (G r) * (F r-G r)^2
  have hP : (fun x => sec k e t (f x) (g x)*(f x-g x)^2) =ᵐ[volume] (fun x => P ‖x‖) := by
    filter_upwards [hf,hg] with x hx hy
    simp only [P,hx,hy]
  let W := fun s => 4*Real.pi * exp s ^ 3 * P (exp s)
  have hW : Integrable W volume := (polar3 P).2 (hs.congr hP)
  have hh : (fun s => V s*H s^2) = fun s => (2*Q*W s - 2*m*H s^2)/(k*e^2) := by
    funext s
    unfold V pot H W P
    rw [lift_sq,ampl_sq]
    have hp := Real.exp_pos (k*e^2*s)
    rw [neg_mul,exp_neg]
    field_simp
  rw [hh,integral_congr_ae hP,(polar3 P).1]
  refine ⟨((hW.const_mul (2*Q)).sub (hi.integrable_sq.const_mul (2*m))).div_const _,?_⟩
  rw [integral_div,integral_sub (hW.const_mul _) (hi.integrable_sq.const_mul _),
    integral_const_mul,integral_const_mul]
end TF081
