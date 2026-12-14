import Conjectures.Tfc.Tf052.Prior45MorseCore
import Conjectures.Tfc.Tf052.Prior45MorseWave
import Conjectures.Tfc.Tf052.Prior45MorseRatio

namespace TF45
open TfcTf000 N11.Morse
theorem morse {N : ℕ} {p α : ℝ} (d : TF45Base.Domain N α p (2*p))
    {u v : ℝ → ℝ} (U : Slide015.Full ⟨N,α,p,2*p⟩ u v)
    (G : IsSolution ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖))
    (C : IsPohozaevCompetitor ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖))
    (L : MorseQ p α (absPow p (fun x : Space N => u ‖x‖)))
    {T : N11.Op N} (hw : N11.Wt N α (N11.wt p (2*p) u))
    (ht : N11.Acts α (N11.wt p (2*p) u) T) : N11.Neg T := by
  refine (morseCore d.hp d.hq U ⟨d.adm,G,C,?_⟩ hw ht).1
  intro h B c v' hh hB hb hc hv
  exact morseRatio d G C (z:=fun t=>wave ⟨N,α,p,2*p⟩ (fun x=>u ‖x‖) h (Real.sqrt t))
    (waveQ d.adm rfl G.1 G.2.2.1 hh hB hb L) hc hv
end TF45
