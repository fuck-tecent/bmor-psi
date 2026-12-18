import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSimple
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairedModule
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterSemidirectNormal

namespace SelectionLeinster

abbrev SingleFactor (d l : ℕ) := VectorSemidirect
  (pairedAction (ι := Fin d) (κ := Fin l))

theorem singleFactor_normalCenterless (d l : ℕ) (hd : 3 ≤ d) :
    NormalCenterless (SingleFactor d l) := by
  letI : Nontrivial (Fin d) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this⟩⟩
  have hcard : 3 ≤ Fintype.card (Fin d) := by simpa using hd
  letI := sl_f2_simple hcard
  apply vectorSemidirect_normalCenterless
    (pairedAction (ι := Fin d) (κ := Fin l)) sl_f2_center_eq_bot
  intro W hW v hv
  exact paired_no_fixed_quotient ⟨0, by omega⟩ hcard W hW v hv

end SelectionLeinster
