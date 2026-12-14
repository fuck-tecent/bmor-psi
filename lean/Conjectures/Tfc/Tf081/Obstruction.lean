import Conjectures.Tfc.Tf081.PotLimit
import Conjectures.Tfc.Tf081.KernelMass
import Conjectures.Tfc.Tf086SmoothTests

open MeasureTheory Filter Topology Set Tf086LocalProof
open TF086compact TF086c DotSpherical
namespace TF081
noncomputable section

def jet := TF082.J physicalKappa trialBubble
def V₀ := TF086compact.pot mellinConst jet 0 (logs trialProfile)

theorem forbid {h : ℝ → ℝ} (hh : MemLp h 2 volume) (hn : ¬ h =ᵐ[volume] (fun _ => 0))
    (hi : Integrable (E h) ν) (hj : Integrable (fun t => V₀ t * (h t)^2) volume)
    (he : (∫ z, E h z ∂ν) + (∫ t, V₀ t * (h t)^2) ≤ 0)
    (h0 : (∫ t, ampl trialProfile t * h t) = 0)
    (h1 : (∫ t, ampl trialProfile t * (2*logs trialProfile t+1) * h t) = 0) : False := by
  obtain ⟨ha,haL,han,hen,_⟩ := trialBubble_mellin
  exact hn (shifted_mellin_zero_of_bound ha haL trialBubble_centered
    (shifted_log_anti trialBubble_exp trialBubble_centered) hh hi hj he h0 h1
    (defect_bound ha haL trialBubble_exp trialBubble_centered han hen
      (.of_forall ground_row_variation) trialBubble_exact.le)
    (row_defect mellinConst jet trialBubble_exp trialBubble_centered (.of_forall ground_row_variation)))

theorem passV {k e t Q m : ℕ → ℝ} {x y : ℕ → ℝ → ℝ}
    (hk : ∀ n,1/2≤k n) (hk' : ∀ n,k n≤2) (he : ∀ n, 0<e n) (ht : ∀ n, 0<t n)
    (he0 : Tendsto e atTop (𝓝 0)) (ht0 : Tendsto t atTop (𝓝 0))
    (hQ : Tendsto (fun n => (Q n-1)/(k n*e n^2)) atTop (𝓝 jet))
    (hm : Tendsto (fun n => (m n-1)/(k n*e n^2)) atTop (𝓝 (-mellinConst/2)))
    (hx : ∀ n s, 0<x n s) (hy : ∀ n s, 0<y n s)
    (hl : ∀ᵐ s ∂volume, Tendsto (fun n => x n s) atTop (𝓝 (trialProfile (Real.exp s))))
    (hr : ∀ᵐ s ∂volume, Tendsto (fun n => y n s) atTop (𝓝 (trialProfile (Real.exp s)))) :
    ∀ᵐ s ∂volume, Tendsto (fun n => TF081.pot (k n) (e n) (t n) (Q n) (m n) s (x n s) (y n s))
      atTop (𝓝 (V₀ s)) := by
  filter_upwards [hl,hr] with s h1 h2
  have hp : 0 < trialProfile (Real.exp s) := bubbleProfile_pos trialC_pos trialR_pos _
  have h := pot_limit s hk hk' he ht he0 ht0 hQ hm (fun n => hx n s) (fun n => hy n s) hp h1 h2
  convert h using 2
  unfold V₀ TF086compact.pot logs
  ring

end
end TF081
