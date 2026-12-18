import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.FourSquares
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun0
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun1
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun2
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun3
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun4
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun5
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun6
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootRun7

namespace Ref939.Roots

theorem exclude : ¬ Pair := by
  apply tab.safe (by decide +kernel) covered
  intro i hi
  change i < 1179 at hi
  by_cases h0 : i < 96
  · exact tab.from_blocks range0 (by omega) (by omega)
  by_cases h1 : i < 216
  · exact tab.from_blocks range1 (by omega) (by omega)
  by_cases h2 : i < 344
  · exact tab.from_blocks range2 (by omega) (by omega)
  by_cases h3 : i < 472
  · exact tab.from_blocks range3 (by omega) (by omega)
  by_cases h4 : i < 620
  · exact tab.from_blocks range4 (by omega) (by omega)
  by_cases h5 : i < 784
  · exact tab.from_blocks range5 (by omega) (by omega)
  by_cases h6 : i < 968
  · exact tab.from_blocks range6 (by omega) (by omega)
  exact tab.from_blocks range7 (by omega) (by omega)

end Ref939.Roots
