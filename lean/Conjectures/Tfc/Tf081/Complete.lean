import Conjectures.Tfc.Tf081.Contradiction
import Conjectures.Tfc.Tf081.LimitFinal
import Conjectures.Tfc.Tf081.LimitBridge
import Conjectures.Tfc.Tf081.MellinEnergy

open MeasureTheory Filter Topology TF082Q Real
namespace TF081

private theorem qpos {k e t : ℝ} (hk : 1/2 ≤ k) (hk' : k ≤ 2) (he : 0<e) (he' : e<1/2) (ht : 0<t)
    {u : X → ℝ} (hu : tuple k e t u) : 0 < interact (k*e^2) (normF k e t u) := by
  have hg := ground hk hk' he he' ht hu
  rw [(norm_moments hk hk' he he' ht hg).2.2.2]
  exact div_pos (hg.isPohozaevCompetitor.interaction_pos hg.isAdmissible)
    (TfcTf000.AlphaZero.momentProduct_pos hg.isSolution.1 hg.isAdmissible.q_pos
      hg.isSolution.2.2.1)

set_option maxHeartbeats 1200000 in
theorem impossible (hup : UpperInput) : ¬ Failure := by
  intro h
  obtain ⟨k,t,e,u,v,ht0,he0,hdata,hl,hr,hq⟩ := doubleLimit hup h
  have hk n := (hdata n).1
  have hk' n := (hdata n).2.1
  have ht n := (hdata n).2.2.1
  have ht' n := (hdata n).2.2.2.1
  have he n := (hdata n).2.2.2.2.1
  have he' n := (hdata n).2.2.2.2.2.1
  have he1 (n) : e n < 1/2 := by linarith [he' n,ht' n]
  have hu n := (hdata n).2.2.2.2.2.2.1
  have hcu n := (hdata n).2.2.2.2.2.2.2.1
  have hv n := (hdata n).2.2.2.2.2.2.2.2.1
  have hcv n := (hdata n).2.2.2.2.2.2.2.2.2.1
  have hne n := (hdata n).2.2.2.2.2.2.2.2.2.2.1
  have hau n := (hdata n).2.2.2.2.2.2.2.2.2.2.2.1
  have hav n := (hdata n).2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨F,hF,hf,hX,hx,hx0⟩ := radialBridge hk hk' he he1 ht hu hcu hau hl
  obtain ⟨G,hG,hg,hY,hy,hy0⟩ := radialBridge hk hk' he he1 ht hv hcv hav hr
  have gu n := ground (hk n) (hk' n) (he n) (he1 n) (ht n) (hu n)
  have gv n := ground (hk n) (hk' n) (he n) (he1 n) (ht n) (hv n)
  choose δ hd hδ using fun n =>
    norm_energy (hk n) (hk' n) (he n) (by linarith [he' n,ht' n]) (ht n) (gu n) (gv n)
      (centeredWitness (gu n) (hcu n)) (centeredWitness (gv n) (hcv n)) (F n) (G n)
      (hf n) (hg n) (hF n) (hG n) (fun s _ => hX.upper n s) (fun s _ => hY.upper n s)
      (hne n)
  let H := fun n s => liftM (k n*e n^2) (fun r => F n r-G n r) s / δ n
  exact TF081.contradiction (H:=H) (δ:=δ) hk hk' ht ht' he he' ht0 he0
    (fun n => qpos (hk n) (hk' n) (he n) (he1 n) (ht n) (hu n)) hq hX hY
    (mul_nonneg (by norm_num) loss_pos.le) hx hy hx0 hy0 (fun _ _ => rfl)
    (fun n => (hδ n).2.1) (fun n => (hδ n).2.2.1) (fun n => (hδ n).2.2.2.1)
    (fun n => (hδ n).2.2.2.2.1) (fun n => (hδ n).2.2.2.2.2)

end TF081
