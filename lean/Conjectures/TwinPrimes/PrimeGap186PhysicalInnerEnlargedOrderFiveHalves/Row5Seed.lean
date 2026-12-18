import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row5Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row5
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 87799⟩,
    ⟨1, 0, 2116, 87799⟩,
    ⟨0, 2, 0, 87799⟩,
    ⟨1, 2, 2116, 87799⟩,
    ⟨0, 4, 0, 87799⟩,
    ⟨1, 4, 2116, 87799⟩,
    ⟨0, 6, 0, 87799⟩,
    ⟨1, 6, 2116, 87799⟩,
    ⟨0, 8, 0, 87799⟩,
    ⟨1, 8, 2116, 87799⟩,
    ⟨0, 10, 0, 87799⟩,
    ⟨1, 10, 2116, 87799⟩,
    ⟨0, 12, 0, 87799⟩,
    ⟨1, 12, 2116, 87799⟩,
    ⟨0, 11, 0, 87799⟩,
    ⟨0, 9, 0, 87799⟩,
    ⟨0, 3, 0, 87799⟩,
    ⟨0, 7, 0, 87799⟩,
    ⟨0, 5, 0, 87799⟩,
    ⟨1, 3, 2116, 87799⟩,
    ⟨1, 5, 2116, 87799⟩,
    ⟨1, 7, 2116, 87799⟩,
    ⟨1, 9, 2116, 87799⟩,
    ⟨1, 11, 2116, 87799⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 87799, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 172647584082610957497726374493765942407362771484116839964214743121729275198122255046)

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
