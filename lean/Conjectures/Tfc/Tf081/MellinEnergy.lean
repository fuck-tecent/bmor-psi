import Conjectures.Tfc.Tf081.MellinPotential
import Conjectures.Tfc.Tf081.NormEnergy

open MeasureTheory Real TfcTf000 TF082Q
open Tf086LocalProof.TF086compact (ν ampl)
noncomputable section
/- Mellin transport as in Tf080, now for the index k * e^2. -/
namespace TF081

set_option maxHeartbeats 1000000 in
theorem norm_energy {k e t : ℝ} {u v : X → ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e ≤ 1/3) (ht : 0<t)
    (hu : IsGroundState (params k e t) u) (hv : IsGroundState (params k e t) v)
    (wu : RadialBoundary.WeakRadialWitness u) (wv : RadialBoundary.WeakRadialWitness v)
    (F G : ℝ → ℝ) (hf : ∀ᵐ x, normF k e t u x = F ‖x‖)
    (hg : ∀ᵐ x, normF k e t v x = G ‖x‖) (hm : Measurable F) (hn : Measurable G)
    (hF : ∀ s, 0 < F (exp s) → s+2/3*log (F (exp s)) ≤ 1)
    (hG : ∀ s, 0 < G (exp s) → s+2/3*log (G (exp s)) ≤ 1)
    (hne : ¬ normF k e t u =ᵐ[volume] normF k e t v) :
    let Q := interact (k*e^2) (normF k e t u)
    let m := ∫ d, K (k*e^2) d
    ∃ δ : ℝ, 0 < δ ∧
      let H := fun s => liftM (k*e^2) (fun r => F r-G r) s / δ
      let V := fun s => pot k e t Q m s (F (exp s)) (G (exp s))
      Measurable H ∧ MemLp H 2 volume ∧ (∫ s, H s^2) = 1 ∧ Integrable (Ek (k*e^2) H) ν ∧
      Integrable (fun s => V s * H s^2) volume ∧
      (∫ z, Ek (k*e^2) H z ∂ν) + (∫ s, V s * H s^2) = 0 := by
  intro Q m
  let h := fun x => normF k e t u x - normF k e t v x
  let R := fun r => F r-G r
  let H := liftM (k*e^2) R
  let V := fun s => pot k e t Q m s (F (exp s)) (G (exp s))
  have hr : ∀ᵐ x, h x = R ‖x‖ := by
    filter_upwards [hf,hg] with x hx hy
    simp only [h,R,hx,hy]
  have hk0 : 0 < k := by linarith
  have ha : 0 < k*e^2 := by positivity
  have hb : k*e^2 ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg e)]
  have he1 : e<1/2 := by linarith
  obtain ⟨hi,hs,hw⟩ := norm_diff hk hk' he he1 ht hu hv wu wv
  have hR : Measurable R := hm.sub hn
  obtain ⟨hcross,hcross'⟩ := mellin ha (by linarith) h h R R hr hr hR hR hi
  have hM : Measurable H := by unfold H liftM ampl; fun_prop
  have hiH : MemLp H 2 volume := by
    have eq : H = liftM (k*e^2) F - liftM (k*e^2) G := by
      funext s
      simp only [H,liftM,ampl,R,Pi.sub_apply,mul_sub]
    rw [eq]
    exact (lift_mem hk hk' he he' ht hu F hf hm hF).sub (lift_mem hk hk' he he' ht hv G hg hn hG)
  obtain ⟨hkin,hke⟩ := kinetic_identity ha hb hM hiH.integrable_sq hcross
  obtain ⟨hpot,hpe⟩ := mellin_potential k e t Q m _ _ F G hf hg hs hiH
  refine unit_energy (V:=V) hM hiH (lift_nonzero hk hk' he he' ht hu hv F G hf hg hne) hkin hpot ?_
  rw [hke,hpe,← hcross',hw,← (norm_moments hk hk' he he1 ht hu).2.2.1]
  unfold Q m H R
  ring
end TF081
