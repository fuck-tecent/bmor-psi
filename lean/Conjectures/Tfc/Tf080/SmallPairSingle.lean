import Conjectures.Tfc.Tf080.SmallPairLimit

/- SPDX-License-Identifier: Apache-2.0
Mellin estimates for one maximizer. Uses the transfer and trial
identities of Tf086SmoothTests.Upstream.Compactness and Bubble by
KamyuRuri, adapted by mili-ux. -/
open MeasureTheory Set Tf086LocalProof
open DotSpherical TF082 TF086compact
namespace TF085

structure Single (τ : ℝ) (f : X → ℝ) (fr : ℝ → ℝ) : Prop where
  hA : MemLp (ampl fr) 2 volume
  hAL : MemLp (fun t => ampl fr t * logs fr t) 2 volume
  hAe : ∀ t, ampl fr t = Real.exp (Real.log (Real.sqrt σ) + 3/2*t + logs fr t)
  hLm : Antitone (logs fr)
  hAn : (∫ t, (ampl fr t)^2) = 1
  hEn : (∫ t, (ampl fr t)^2 * logs fr t) = 0
  hF : J physicalKappa trialBubble - τ * (∫ t, (ampl trialProfile t * logs trialProfile t)^2) / 2 ≤
    physicalValue τ f
  hFu : physicalValue τ f ≤ J physicalKappa trialBubble
  hM : (∫ t, (ampl fr t * logs fr t)^2) ≤ ∫ t, (ampl trialProfile t * logs trialProfile t)^2
  pos : ∀ r, 0 < r → 0 < fr r

theorem pairSingle {τ : ℝ} {f : X → ℝ} {fr : ℝ → ℝ}
    (ht : 0 < τ) (hf : TF086transfer.admissible f)
    (hm : ∀ v, TF086transfer.admissible v → physicalValue τ v ≤ physicalValue τ f)
    (hr : ∀ᵐ x ∂volume, f x = fr ‖x‖) (hd : AntitoneOn fr (Ioi 0))
    (sharp : RadialSharp) : Single τ f fr := by
  have hpos := TF086transfer.profile_pos (κ := physicalKappa) ht.le hf hm hr hd
  obtain ⟨he,hanti⟩ := transport_log (show 0 < σ by unfold σ; positivity) hpos hd
  obtain ⟨ha,hal,han,hen,hM⟩ := transport_moments hr hd hf.1.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have htrial := trialBubble_mellin.2.2.2.2
  have hu := (sharp f ((TF086transfer.adm_iff f).mp hf) ⟨fr,hd,hr⟩).1
  have hl := hm trialBubble trialBubble_admissible
  rw [physicalValue_eq trialBubble_admissible,physicalValue_eq hf] at hl
  refine ⟨ha,hal,he,hanti,han,hen,?_,?_,?_,hpos⟩
  · rwa [physicalValue_eq hf,htrial]
  · rw [physicalValue_eq hf]
    have hnn : 0 ≤ M f := integral_nonneg fun _ => sq_nonneg _
    exact (sub_le_self _ (by positivity)).trans hu
  · rw [htrial,hM]
    change TF086transfer.M f ≤ _
    rw [TF086transfer.M_eq]
    exact TF086c.penalty_trial ht hu hl

end TF085
