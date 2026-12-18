import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row0Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row0
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89432⟩,
    ⟨1, 0, 93, 89432⟩,
    ⟨0, 2, 0, 89432⟩,
    ⟨1, 2, 93, 89432⟩,
    ⟨0, 4, 0, 89432⟩,
    ⟨1, 4, 93, 89432⟩,
    ⟨0, 6, 0, 89432⟩,
    ⟨1, 6, 93, 89432⟩,
    ⟨0, 8, 0, 89432⟩,
    ⟨1, 8, 93, 89432⟩,
    ⟨0, 10, 0, 89432⟩,
    ⟨1, 10, 93, 89432⟩,
    ⟨0, 12, 0, 89432⟩,
    ⟨1, 12, 93, 89432⟩,
    ⟨0, 11, 0, 89432⟩,
    ⟨0, 9, 0, 89432⟩,
    ⟨0, 3, 0, 89432⟩,
    ⟨0, 7, 0, 89432⟩,
    ⟨0, 5, 0, 89432⟩,
    ⟨1, 3, 93, 89432⟩,
    ⟨1, 5, 93, 89432⟩,
    ⟨1, 7, 93, 89432⟩,
    ⟨1, 9, 93, 89432⟩,
    ⟨1, 11, 93, 89432⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89432, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 972818079986638524348745384881467162988113492636435136973517634377423610683)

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
