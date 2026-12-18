import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row1Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row1
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89909⟩,
    ⟨1, 0, 6, 89909⟩,
    ⟨0, 2, 0, 89909⟩,
    ⟨1, 2, 6, 89909⟩,
    ⟨0, 4, 0, 89909⟩,
    ⟨1, 4, 6, 89909⟩,
    ⟨0, 6, 0, 89909⟩,
    ⟨1, 6, 6, 89909⟩,
    ⟨0, 8, 0, 89909⟩,
    ⟨1, 8, 6, 89909⟩,
    ⟨0, 10, 0, 89909⟩,
    ⟨1, 10, 6, 89909⟩,
    ⟨0, 12, 0, 89909⟩,
    ⟨1, 12, 6, 89909⟩,
    ⟨0, 11, 0, 89909⟩,
    ⟨0, 9, 0, 89909⟩,
    ⟨0, 3, 0, 89909⟩,
    ⟨0, 7, 0, 89909⟩,
    ⟨0, 5, 0, 89909⟩,
    ⟨1, 3, 6, 89909⟩,
    ⟨1, 5, 6, 89909⟩,
    ⟨1, 7, 6, 89909⟩,
    ⟨1, 9, 6, 89909⟩,
    ⟨1, 11, 6, 89909⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89909, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 104214993224935874583462678006223995286615043366929501826821954995992281141309879412220)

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
