import Conjectures.MolsTen.UuTargetKleinFour.CarrierFormula

namespace KTen.Front.Carrier

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem rows_eq : ∀ k : Fin 4, ∀ e : Fin 36,
    (carrier k.val).getD e.val 0 = wordRow k.val e.val := by
  decide +kernel

theorem row_eq (k e : Nat) (hk : k < 4) (he : e < 36) :
    (carrier k).getD e 0 = wordRow k e :=
  rows_eq ⟨k,hk⟩ ⟨e,he⟩

end KTen.Front.Carrier
