import Conjectures.Tfc.Tf080.MellinPotential
import Conjectures.Tfc.Tf080.NormEnergy

open MeasureTheory Real TfcTf000 TF082Q
open Tf086LocalProof.TF086compact (ν ampl)
noncomputable section
namespace TF080

set_option maxHeartbeats 1000000 in
theorem norm_energy {e t : ℝ} {u v : X → ℝ} (he : 0<e) (he' : e ≤ 1/2) (ht : 0<t)
    (hu : IsGroundState (params e t) u) (hv : IsGroundState (params e t) v)
    (wu : RadialBoundary.WeakRadialWitness u) (wv : RadialBoundary.WeakRadialWitness v)
    (F G : ℝ → ℝ) (hf : ∀ᵐ x, normF e t u x = F ‖x‖)
    (hg : ∀ᵐ x, normF e t v x = G ‖x‖) (hm : Measurable F) (hn : Measurable G)
    (hF : ∀ s, 0 < F (exp s) → s+2/3*log (F (exp s)) ≤ 1)
    (hG : ∀ s, 0 < G (exp s) → s+2/3*log (G (exp s)) ≤ 1)
    (hne : ¬ normF e t u =ᵐ[volume] normF e t v) :
    let Q := interact (e^2) (normF e t u)
    let m := ∫ d, K (e^2) d
    ∃ δ : ℝ, 0 < δ ∧
      let H := fun s => liftM (e^2) (fun r => F r-G r) s / δ
      let V := fun s => pot e t Q m s (F (exp s)) (G (exp s))
      Measurable H ∧ MemLp H 2 volume ∧ (∫ s, H s^2) = 1 ∧ Integrable (Ek (e^2) H) ν ∧
      Integrable (fun s => V s * H s^2) volume ∧
      (∫ z, Ek (e^2) H z ∂ν) + (∫ s, V s * H s^2) = 0 := by
  intro Q m
  let h := fun x => normF e t u x - normF e t v x
  let R := fun r => F r-G r
  let H := liftM (e^2) R
  let V := fun s => pot e t Q m s (F (exp s)) (G (exp s))
  have hr : ∀ᵐ x, h x = R ‖x‖ := by
    filter_upwards [hf,hg] with x hx hy
    simp only [h,R,hx,hy]
  have ha : 0 < e^2 := by positivity
  have hb : e^2 ≤ 1/2 := by nlinarith
  have he1 : e<1 := by linarith
  obtain ⟨hi,hs,hw⟩ := norm_diff he he1 ht hu hv wu wv
  have hR : Measurable R := hm.sub hn
  obtain ⟨hcross,hcross'⟩ := mellin ha (by linarith) h h R R hr hr hR hR hi
  have hM : Measurable H := by unfold H liftM ampl; fun_prop
  have hiH : MemLp H 2 volume := by
    have eq : H = liftM (e^2) F - liftM (e^2) G := by
      funext s
      simp only [H,liftM,ampl,R,Pi.sub_apply,mul_sub]
    rw [eq]
    exact (lift_mem he he' ht hu F hf hm hF).sub (lift_mem he he' ht hv G hg hn hG)
  obtain ⟨hkin,hke⟩ := kinetic_identity ha hb hM hiH.integrable_sq hcross
  obtain ⟨hpot,hpe⟩ := mellin_potential e t Q m _ _ F G hf hg hs hiH
  refine unit_energy (V:=V) hM hiH (lift_nonzero he he' ht hu hv F G hf hg hne) hkin hpot ?_
  rw [hke,hpe,← hcross',hw,← (norm_moments he he1 ht hu).2.2.1]
  unfold Q m H R
  ring
end TF080
