import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row0Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row0
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89912⟩,
    ⟨1, 0, 3, 89912⟩,
    ⟨0, 2, 0, 89912⟩,
    ⟨1, 2, 3, 89912⟩,
    ⟨0, 4, 0, 89912⟩,
    ⟨1, 4, 3, 89912⟩,
    ⟨0, 6, 0, 89912⟩,
    ⟨1, 6, 3, 89912⟩,
    ⟨0, 8, 0, 89912⟩,
    ⟨1, 8, 3, 89912⟩,
    ⟨0, 10, 0, 89912⟩,
    ⟨1, 10, 3, 89912⟩,
    ⟨0, 12, 0, 89912⟩,
    ⟨1, 12, 3, 89912⟩,
    ⟨0, 11, 0, 89912⟩,
    ⟨0, 9, 0, 89912⟩,
    ⟨0, 3, 0, 89912⟩,
    ⟨0, 7, 0, 89912⟩,
    ⟨0, 5, 0, 89912⟩,
    ⟨1, 3, 3, 89912⟩,
    ⟨1, 5, 3, 89912⟩,
    ⟨1, 7, 3, 89912⟩,
    ⟨1, 9, 3, 89912⟩,
    ⟨1, 11, 3, 89912⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89912, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 1945636159973277048697490769762934325976226985272870273947035268754847221367)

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
