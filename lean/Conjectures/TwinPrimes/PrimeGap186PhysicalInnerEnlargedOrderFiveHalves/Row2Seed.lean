import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row2Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row2
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89865⟩,
    ⟨1, 0, 50, 89865⟩,
    ⟨0, 2, 0, 89865⟩,
    ⟨1, 2, 50, 89865⟩,
    ⟨0, 4, 0, 89865⟩,
    ⟨1, 4, 50, 89865⟩,
    ⟨0, 6, 0, 89865⟩,
    ⟨1, 6, 50, 89865⟩,
    ⟨0, 8, 0, 89865⟩,
    ⟨1, 8, 50, 89865⟩,
    ⟨0, 10, 0, 89865⟩,
    ⟨1, 10, 50, 89865⟩,
    ⟨0, 12, 0, 89865⟩,
    ⟨1, 12, 50, 89865⟩,
    ⟨0, 11, 0, 89865⟩,
    ⟨0, 9, 0, 89865⟩,
    ⟨0, 3, 0, 89865⟩,
    ⟨0, 7, 0, 89865⟩,
    ⟨0, 5, 0, 89865⟩,
    ⟨1, 3, 50, 89865⟩,
    ⟨1, 5, 50, 89865⟩,
    ⟨1, 7, 50, 89865⟩,
    ⟨1, 9, 50, 89865⟩,
    ⟨1, 11, 50, 89865⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89865, Physical186.Coarse.Graph.T52.faceUses⟩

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
