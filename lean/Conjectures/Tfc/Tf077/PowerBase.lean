import Mathlib
import Conjectures.Tfc.Route251.Part4Band

open TfcRoute251

namespace Tf77

noncomputable def pfield (q : ℝ) : Field :=
  ⟨fun t => vI t ^ (2 * max q 3 - 4),
    continuous_vI.rpow_const (fun _ => Or.inr (by linarith [le_max_right q 3]))⟩

theorem pfield_apply {q : ℝ} (hq : 3 ≤ q) (t : I) :
    pfield q t = vI t ^ (2 * q - 4) := by
  change vI t ^ (2 * max q 3 - 4) = _
  rw [max_eq_left hq]

end Tf77
