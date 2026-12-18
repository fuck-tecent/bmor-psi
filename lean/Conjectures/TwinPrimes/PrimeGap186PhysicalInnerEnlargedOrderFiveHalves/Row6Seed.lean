import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row6Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row6
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 84271⟩,
    ⟨1, 0, 5644, 84271⟩,
    ⟨0, 2, 0, 84271⟩,
    ⟨1, 2, 5644, 84271⟩,
    ⟨0, 4, 0, 84271⟩,
    ⟨1, 4, 5644, 84271⟩,
    ⟨0, 6, 0, 84271⟩,
    ⟨1, 6, 5644, 84271⟩,
    ⟨0, 8, 0, 84271⟩,
    ⟨1, 8, 5644, 84271⟩,
    ⟨0, 10, 0, 84271⟩,
    ⟨1, 10, 5644, 84271⟩,
    ⟨0, 12, 0, 84271⟩,
    ⟨1, 12, 5644, 84271⟩,
    ⟨0, 11, 0, 84271⟩,
    ⟨0, 9, 0, 84271⟩,
    ⟨0, 3, 0, 84271⟩,
    ⟨0, 7, 0, 84271⟩,
    ⟨0, 5, 0, 84271⟩,
    ⟨1, 3, 5644, 84271⟩,
    ⟨1, 5, 5644, 84271⟩,
    ⟨1, 7, 5644, 84271⟩,
    ⟨1, 9, 5644, 84271⟩,
    ⟨1, 11, 5644, 84271⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 84271, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 318892272598994153862357459532256390686915460266580469356831924330345615825408336269)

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
