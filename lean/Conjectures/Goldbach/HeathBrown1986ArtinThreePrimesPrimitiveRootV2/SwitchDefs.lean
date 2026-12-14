import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Setup

/-!
# Rectangular prime sums for the switched sieve

All three factors vary independently. Removing the congruence and
divisibility conditions defines the mass used for the main term.
-/

noncomputable section
namespace HBArtin

def switchProd (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

def switchBox (a A b B c C : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc a A).filter Nat.Prime) ×ˢ
    (((Finset.Icc b B).filter Nat.Prime) ×ˢ ((Finset.Icc c C).filter Nat.Prime))

end HBArtin
