import Conjectures.Tfc.Tf052.MidRaw
import Conjectures.Tfc.Tf052.MidCore

open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile Tf051Proof
namespace TF52

theorem mid {N : ℕ} {p t : ℝ} {f g : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 ≤ t)
    (hf : Champion p t f) (hg : Champion p t g) :
    let w := fun x => (f x+g x)/2
    massL2 w = 1-massL2 (f-g)/4 ∧ Proper t w ∧
    massL2 w*liftA N p t*(1-localLq (2/p) w)+t*((entropy f+entropy g)/2-entropy w) ≤
      (criticalForm (f-g)-(J t f+liftB N p t)*massL2 (f-g))/4 := by
  obtain ⟨hw,hw'⟩ := midRaw hn hp hu ht hf hg
  exact midCore hn hp ht hf hg hw hw'

end TF52
