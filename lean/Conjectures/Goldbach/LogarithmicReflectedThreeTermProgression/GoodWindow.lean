import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WindowT
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WindowP
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.TraceFourier

namespace ShortAP
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {σ : ℝ} {w f d : ZMod q → ℝ}

theorem good_estimates (hp : q.Prime) (hq : 2 < q) (hs : 0 < σ) (hs' : σ ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hfw : ∀ x, f x ≤ w x)
    (hd : ∀ x, 0 ≤ d x) (hd' : ∀ x, d x ≤ 1)
    (hw : energy (Δ w) ≤ σ^4) (hc : traceSix w ≤ σ^6)
    (hg : ∀ ξ, ‖hat (f-d) ξ‖ ≤ σ) :
    energy (f-d)^2 ≤ 3000*σ + 3*signedT w f ∧
    (countAP d - countAP f)^2 ≤ 38*σ + 36*Real.sqrt (energy (f-d)) + 4*signedP w f ∧
    |density f - density d| ≤ σ := by
  have hu := norm_hat_Δ_P_le hp hq hs.le hf hfw (Window.density_le hs.le hs' hw) hc
  exact ⟨Window.energy_cost hs.le hs' hf hfw hd hd' hw hg,
    Window.ap_cost hp hq hs.le hs' hf hfw hd hd' hw hg hu, Window.density_diff hg⟩

end ShortAP
