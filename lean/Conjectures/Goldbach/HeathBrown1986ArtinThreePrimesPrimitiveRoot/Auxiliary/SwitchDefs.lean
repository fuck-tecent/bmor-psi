import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.Setup

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchDefs.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Rectangular prime sums for the switched sieve

All three factors vary independently. Removing the congruence and
divisibility conditions defines the mass used for the main term.
-/

noncomputable section
namespace HBFixedSieve

def switchProd (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.1 * t.2.2

def switchBox (a A b B c C : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc a A).filter Nat.Prime) ×ˢ
    (((Finset.Icc b B).filter Nat.Prime) ×ˢ ((Finset.Icc c C).filter Nat.Prime))

end HBFixedSieve
