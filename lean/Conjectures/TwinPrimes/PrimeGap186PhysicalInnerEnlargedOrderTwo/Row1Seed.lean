import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row1Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row1
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 81645⟩,
    ⟨1, 0, 5644, 81645⟩,
    ⟨0, 2, 0, 81645⟩,
    ⟨1, 2, 5644, 81645⟩,
    ⟨0, 4, 0, 81645⟩,
    ⟨1, 4, 5644, 81645⟩,
    ⟨0, 6, 0, 81645⟩,
    ⟨1, 6, 5644, 81645⟩,
    ⟨0, 8, 0, 81645⟩,
    ⟨1, 8, 5644, 81645⟩,
    ⟨0, 10, 0, 81645⟩,
    ⟨1, 10, 5644, 81645⟩,
    ⟨0, 12, 0, 81645⟩,
    ⟨1, 12, 5644, 81645⟩,
    ⟨0, 11, 0, 81645⟩,
    ⟨0, 9, 0, 81645⟩,
    ⟨0, 3, 0, 81645⟩,
    ⟨0, 7, 0, 81645⟩,
    ⟨0, 5, 0, 81645⟩,
    ⟨1, 3, 5644, 81645⟩,
    ⟨1, 5, 5644, 81645⟩,
    ⟨1, 7, 5644, 81645⟩,
    ⟨1, 9, 5644, 81645⟩,
    ⟨1, 11, 5644, 81645⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 81645, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 371371158916669046105464410392417195598552262999934835473033604264232929914370071930)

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
