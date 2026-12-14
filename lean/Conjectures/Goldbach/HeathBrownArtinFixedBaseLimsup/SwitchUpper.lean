import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.SwitchBounds
import Conjectures.Goldbach.HeathBrownArtinFixedBaseLimsup.TripleBound

open Dyadic2k.P3star.FixedBase

/-!
# Upper bound for the three-prime contribution

The bound for the continuous volume has already been converted to
a count of triples with distinguished positions. The factor of six
is removed by the count of distinct permutations.
-/

noncomputable section
namespace FixedArtin
open Filter

theorem switch_upper (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) :
    ∀ᶠ H : ℕ in atTop,
      ((switchSet H).card : ℝ) ≤ (597/1000 : ℝ) * (30/8) * Cstar / 32 * mass H := by
  filter_upwards [switch_of_triple_bound hg (c := 597/1000) (by norm_num), triple_bound]
    with H hs ht
  exact hs ht

end FixedArtin
