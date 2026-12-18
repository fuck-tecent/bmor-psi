import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row10Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row10
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 73061⟩,
    ⟨1, 0, 16854, 73061⟩,
    ⟨0, 2, 0, 73061⟩,
    ⟨1, 2, 16854, 73061⟩,
    ⟨0, 4, 0, 73061⟩,
    ⟨1, 4, 16854, 73061⟩,
    ⟨0, 6, 0, 73061⟩,
    ⟨1, 6, 16854, 73061⟩,
    ⟨0, 8, 0, 73061⟩,
    ⟨1, 8, 16854, 73061⟩,
    ⟨0, 10, 0, 73061⟩,
    ⟨1, 10, 16854, 73061⟩,
    ⟨0, 12, 0, 73061⟩,
    ⟨1, 12, 16854, 73061⟩,
    ⟨0, 11, 0, 73061⟩,
    ⟨0, 9, 0, 73061⟩,
    ⟨0, 3, 0, 73061⟩,
    ⟨0, 7, 0, 73061⟩,
    ⟨0, 5, 0, 73061⟩,
    ⟨1, 3, 16854, 73061⟩,
    ⟨1, 5, 16854, 73061⟩,
    ⟨1, 7, 16854, 73061⟩,
    ⟨1, 9, 16854, 73061⟩,
    ⟨1, 11, 16854, 73061⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 73061, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 678885117527731668597200276495277501650265504147432386101099432770420951841309757866559)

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
