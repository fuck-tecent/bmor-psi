import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row5Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row5
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 77821⟩,
    ⟨1, 0, 11704, 77821⟩,
    ⟨0, 2, 0, 77821⟩,
    ⟨1, 2, 11704, 77821⟩,
    ⟨0, 4, 0, 77821⟩,
    ⟨1, 4, 11704, 77821⟩,
    ⟨0, 6, 0, 77821⟩,
    ⟨1, 6, 11704, 77821⟩,
    ⟨0, 8, 0, 77821⟩,
    ⟨1, 8, 11704, 77821⟩,
    ⟨0, 10, 0, 77821⟩,
    ⟨1, 10, 11704, 77821⟩,
    ⟨0, 12, 0, 77821⟩,
    ⟨1, 12, 11704, 77821⟩,
    ⟨0, 11, 0, 77821⟩,
    ⟨0, 9, 0, 77821⟩,
    ⟨0, 3, 0, 77821⟩,
    ⟨0, 7, 0, 77821⟩,
    ⟨0, 5, 0, 77821⟩,
    ⟨1, 3, 11704, 77821⟩,
    ⟨1, 5, 11704, 77821⟩,
    ⟨1, 7, 11704, 77821⟩,
    ⟨1, 9, 11704, 77821⟩,
    ⟨1, 11, 11704, 77821⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 77821, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 284729049349523137788698882070867828284272658152989965583266935555097442687617269791902)

def init := starting (rowWidth x.1) x.1.atoms (Trim186.atoms fam x.1)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def seedPack : Store.freezeSet (rowWidth x.1) init (List.range inputs.length) := by
  unfold Store.freezeSet
  refine ⟨?x,?_⟩
  swap
  conv =>
    rhs
    reduce
