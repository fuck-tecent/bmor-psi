import Conjectures.Tfc.Tf052.Prior45Isolate
import Conjectures.Tfc.Tf052.Prior45Isolated
import Conjectures.Tfc.Tf052.Prior45MorseJoin
import Conjectures.Tfc.Tf052.Prior45LiftUnique
import Conjectures.Tfc.Tf052.Prior45Select

namespace TF45
theorem finish (N : ℕ) (hn : 1 ≤ N) (p : ℝ) (hp : 1 < p) (hu : p < 2) :
    Tf52Prior041.Height041.UniqueAt N p := by
  have hp0 := zero_lt_one.trans hp
  have hm : 1 < 2/p := (one_lt_div hp0).mpr hu
  have hm' : 2/p < 2 := (div_lt_iff₀ hp0).mpr (by linarith)
  intro f g
  exact liftUnique hn hp hu (fun hf cf => isolated hn hp hu (fun hf => anti hn hm hm' hf) hf cf)
    (localQUnique hn hp hu)
end TF45
