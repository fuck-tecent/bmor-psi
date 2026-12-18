import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row3Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row3
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 73189⟩,
    ⟨1, 0, 14045, 73189⟩,
    ⟨0, 2, 0, 73189⟩,
    ⟨1, 2, 14045, 73189⟩,
    ⟨0, 4, 0, 73189⟩,
    ⟨1, 4, 14045, 73189⟩,
    ⟨0, 6, 0, 73189⟩,
    ⟨1, 6, 14045, 73189⟩,
    ⟨0, 8, 0, 73189⟩,
    ⟨1, 8, 14045, 73189⟩,
    ⟨0, 10, 0, 73189⟩,
    ⟨1, 10, 14045, 73189⟩,
    ⟨0, 12, 0, 73189⟩,
    ⟨1, 12, 14045, 73189⟩,
    ⟨0, 11, 0, 73189⟩,
    ⟨0, 9, 0, 73189⟩,
    ⟨0, 3, 0, 73189⟩,
    ⟨0, 7, 0, 73189⟩,
    ⟨0, 5, 0, 73189⟩,
    ⟨1, 3, 14045, 73189⟩,
    ⟨1, 5, 14045, 73189⟩,
    ⟨1, 7, 14045, 73189⟩,
    ⟨1, 9, 14045, 73189⟩,
    ⟨1, 11, 14045, 73189⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 73189, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 879039426963239495130911648833221500851528585721840063115768402316963809989322625360687)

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
