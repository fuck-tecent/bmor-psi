import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row0Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row0
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 84622⟩,
    ⟨1, 0, 2667, 84622⟩,
    ⟨0, 2, 0, 84622⟩,
    ⟨1, 2, 2667, 84622⟩,
    ⟨0, 4, 0, 84622⟩,
    ⟨1, 4, 2667, 84622⟩,
    ⟨0, 6, 0, 84622⟩,
    ⟨1, 6, 2667, 84622⟩,
    ⟨0, 8, 0, 84622⟩,
    ⟨1, 8, 2667, 84622⟩,
    ⟨0, 10, 0, 84622⟩,
    ⟨1, 10, 2667, 84622⟩,
    ⟨0, 12, 0, 84622⟩,
    ⟨1, 12, 2667, 84622⟩,
    ⟨0, 11, 0, 84622⟩,
    ⟨0, 9, 0, 84622⟩,
    ⟨0, 3, 0, 84622⟩,
    ⟨0, 7, 0, 84622⟩,
    ⟨0, 5, 0, 84622⟩,
    ⟨1, 3, 2667, 84622⟩,
    ⟨1, 5, 2667, 84622⟩,
    ⟨1, 7, 2667, 84622⟩,
    ⟨1, 9, 2667, 84622⟩,
    ⟨1, 11, 2667, 84622⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 84622, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 455073596818869648666575254848316642707046622606905356289704840667780613418217739)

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
