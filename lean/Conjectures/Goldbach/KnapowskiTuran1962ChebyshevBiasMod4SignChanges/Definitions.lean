import Mathlib

namespace Nat

def primeCountingMod (n q : ℕ) (r : ZMod q) : ℕ :=
  ((primesLE n).filter (fun p => HMod.hMod p q = r.val)).card

theorem primeCountingMod_natCast_eq_card_filter_mod (n q r : ℕ) :
    primeCountingMod n q (r : ZMod q) =
      ((Finset.Icc 1 n).filter (fun p => p.Prime ∧ HMod.hMod p q = HMod.hMod r q)).card := by
  rw [primeCountingMod, ZMod.val_natCast, primesLE_eq_filter_Icc_one, Finset.filter_filter]

end Nat
