import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row2Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row2
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 77536⟩,
    ⟨1, 0, 9753, 77536⟩,
    ⟨0, 2, 0, 77536⟩,
    ⟨1, 2, 9753, 77536⟩,
    ⟨0, 4, 0, 77536⟩,
    ⟨1, 4, 9753, 77536⟩,
    ⟨0, 6, 0, 77536⟩,
    ⟨1, 6, 9753, 77536⟩,
    ⟨0, 8, 0, 77536⟩,
    ⟨1, 8, 9753, 77536⟩,
    ⟨0, 10, 0, 77536⟩,
    ⟨1, 10, 9753, 77536⟩,
    ⟨0, 12, 0, 77536⟩,
    ⟨1, 12, 9753, 77536⟩,
    ⟨0, 11, 0, 77536⟩,
    ⟨0, 9, 0, 77536⟩,
    ⟨0, 3, 0, 77536⟩,
    ⟨0, 7, 0, 77536⟩,
    ⟨0, 5, 0, 77536⟩,
    ⟨1, 3, 9753, 77536⟩,
    ⟨1, 5, 9753, 77536⟩,
    ⟨1, 7, 9753, 77536⟩,
    ⟨1, 9, 9753, 77536⟩,
    ⟨1, 11, 9753, 77536⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 77536, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 375712907295188452997859895016102431079399481768721281584760042798070337266539855994)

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
