import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row3Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row3
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 86350⟩,
    ⟨1, 0, 3175, 86350⟩,
    ⟨0, 2, 0, 86350⟩,
    ⟨1, 2, 3175, 86350⟩,
    ⟨0, 4, 0, 86350⟩,
    ⟨1, 4, 3175, 86350⟩,
    ⟨0, 6, 0, 86350⟩,
    ⟨1, 6, 3175, 86350⟩,
    ⟨0, 8, 0, 86350⟩,
    ⟨1, 8, 3175, 86350⟩,
    ⟨0, 10, 0, 86350⟩,
    ⟨1, 10, 3175, 86350⟩,
    ⟨0, 12, 0, 86350⟩,
    ⟨1, 12, 3175, 86350⟩,
    ⟨0, 11, 0, 86350⟩,
    ⟨0, 9, 0, 86350⟩,
    ⟨0, 3, 0, 86350⟩,
    ⟨0, 7, 0, 86350⟩,
    ⟨0, 5, 0, 86350⟩,
    ⟨1, 3, 3175, 86350⟩,
    ⟨1, 5, 3175, 86350⟩,
    ⟨1, 7, 3175, 86350⟩,
    ⟨1, 9, 3175, 86350⟩,
    ⟨1, 11, 3175, 86350⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 86350, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 75682691106716980613873370213202947071873965829030463659713218344645940535199756527377)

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
