import Conjectures.Tfc.Tf045.Isolate
import Conjectures.Tfc.Tf045.Isolated
import Conjectures.Tfc.Tf045.MorseJoin
import Conjectures.Tfc.Tf045.LiftUnique
import Conjectures.Tfc.Tf045.Select

namespace TF45
theorem finish (N : ℕ) (hn : 1 ≤ N) (p : ℝ) (hp : 1 < p) (hu : p < 2) :
    Tf45Prior041.Height041.UniqueAt N p := by
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  intro f g
  exact liftUnique hn hp hu (fun hf cf => isolated hn hp hu (fun hf => anti hn hm hm' hf) hf cf)
    (localQUnique hn hp hu)
end TF45
