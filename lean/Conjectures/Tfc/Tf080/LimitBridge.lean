import Conjectures.Tfc.Tf080.LimitRadial
import Conjectures.Tfc.Tf080.ConfineTail
import Conjectures.Tfc.Tf080.NormLaw

open MeasureTheory Filter Topology Set TF082Q Real
open Tf086LocalProof.TF086compact (ampl ampl_sq)
open Tf086LocalProof.DotSpherical
noncomputable section
namespace TF080

private theorem radialPick {e t : ℝ} {u : X → ℝ} (he : 0 < e) (he' : e < 1)
    (ht : 0 < t) (hu : tuple e t u) (hc : TF082.centered (fun x => u (0+x))) :
    ∃ F : ℝ → ℝ, Measurable F ∧ (∀ᵐ x ∂volume, normF e t u x = F ‖x‖) ∧
      (∀ r, 0 < r → 0 < F r) ∧ Antitone (fun s => F (exp s)) := by
  have hw := ground he he' ht hu
  obtain ⟨r,hr,hp,ha⟩ := norm_radial he' hw (centeredWitness hw hc)
  have hd : Antitone (fun s => r (exp s)) :=
    fun _ _ h => hr (exp_pos _) (exp_pos _) (exp_le_exp.mpr h)
  refine ⟨fun x => r (exp (log x)),hd.measurable.comp Real.measurable_log,?_,?_,?_⟩
  · filter_upwards [ha,(volume : Measure X).ae_ne (0:X)] with x hx hx'
    exact hx.trans (congrArg r (exp_log (norm_pos_iff.mpr hx')).symm)
  · exact fun _ _ => hp _ (exp_pos _)
  · simpa only [log_exp] using hd

theorem radialBridge {e t : ℕ → ℝ} {u : ℕ → X → ℝ}
    (he : ∀ n, 0 < e n) (he' : ∀ n, e n < 1) (ht : ∀ n, 0 < t n)
    (hu : ∀ n, tuple (e n) (t n) (u n))
    (hc : ∀ n, TF082.centered (fun x => u n (0+x)))
    (ha : ∀ n, 1-area (normF (e n) (t n) (u n)) ≤ 6*loss*t n*(e n)^2)
    (hl : ∀ᵐ x ∂volume, Tendsto (fun n => normF (e n) (t n) (u n) x)
      atTop (𝓝 (trialBubble x))) :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, Measurable (F n)) ∧
      (∀ n, ∀ᵐ x ∂volume, normF (e n) (t n) (u n) x = F n ‖x‖) ∧
      Tight (fun n s => F n (exp s)) ∧
      (∀ n, MM (e n) (t n) (6*loss) (fun s => F n (exp s))) ∧
      (∀ᵐ s ∂volume, Tendsto (fun n => F n (exp s)) atTop (𝓝 (trialProfile (exp s)))) := by
  choose F hm hr hp hd using fun n => radialPick (he n) (he' n) (ht n) (hu n) (hc n)
  have hx (n : ℕ) := rawMoments (he n) (he' n) (ht n) (hu n) (hm n) (hp n) (hr n) (ha n)
  have hX : ∀ᵐ s ∂volume, Tendsto (fun n => F n (exp s)) atTop (𝓝 (trialProfile (exp s))) := by
    apply radial_ae_exp (P := fun r => Tendsto (fun n => F n r) atTop (𝓝 (trialProfile r)))
    filter_upwards [ae_all_iff.mpr hr,hl] with x hx hl'
    simpa only [hx,trialBubble_profile] using hl'
  refine ⟨F,hm,hr,?_,fun n => (hx n).1,hX⟩
  refine ⟨fun n s => hp n _ (exp_pos _),hd,?_,?_,?_⟩
  · intro n
    change Integrable (fun s => ampl (F n) s ^ 2) volume
    simp_rw [ampl_sq]
    exact (hx n).1.2.2.2.2
  · intro n
    change (∫ s, ampl (F n) s ^ 2) ≤ 1
    simp_rw [ampl_sq]
    exact (hx n).2
  · obtain ⟨ha',_,hn,_⟩ := trialBubble_mellin
    refine ⟨fun s => ampl trialProfile s ^ 2,ha'.integrable_sq,hn,?_⟩
    filter_upwards [hX] with s hs
    exact (hs.const_mul (Real.sqrt (4*Real.pi) * exp (3/2*s))).pow 2

end TF080
