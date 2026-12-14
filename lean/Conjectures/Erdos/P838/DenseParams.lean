import Conjectures.Erdos.P838.DenseBounds
import Conjectures.Erdos.P838.PosetScalesFinite
import Conjectures.Erdos.P838.TreeFinal

noncomputable section
open Filter
namespace Erdos838

theorem restriction : Restriction := by
  apply Tree.restrict
  intro H hH κ hk
  filter_upwards [Tree.ScaleChoice.power_limit H hH κ hk] with L h
  obtain ⟨R,J,e,hm,hle,harith⟩ := h
  exact ⟨_,hm,hle,Tree.denseScales_of_arithmetic (by omega) harith⟩

end Erdos838
