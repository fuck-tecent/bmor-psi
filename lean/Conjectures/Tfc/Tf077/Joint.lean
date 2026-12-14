import Conjectures.Tfc.Q4OneOrbitNearBase

namespace Tf77

open TfcRoute251 Route255Cert

noncomputable def zStar : Field :=
  ⟨fun t => Real.log (yStarField t), yStarField.continuous.log (fun t => (yStar_pos t).ne')⟩

lemma zStar_apply (t : I) : zStar t = Real.log (yStarField t) := rfl

lemma exp_zStar (t : I) : Real.exp (zStar t) = yStarField t :=
  Real.exp_log (yStar_pos t)

end Tf77
