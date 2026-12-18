import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row4Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row4
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 70435⟩,
    ⟨1, 0, 16854, 70435⟩,
    ⟨0, 2, 0, 70435⟩,
    ⟨1, 2, 16854, 70435⟩,
    ⟨0, 4, 0, 70435⟩,
    ⟨1, 4, 16854, 70435⟩,
    ⟨0, 6, 0, 70435⟩,
    ⟨1, 6, 16854, 70435⟩,
    ⟨0, 8, 0, 70435⟩,
    ⟨1, 8, 16854, 70435⟩,
    ⟨0, 10, 0, 70435⟩,
    ⟨1, 10, 16854, 70435⟩,
    ⟨0, 12, 0, 70435⟩,
    ⟨1, 12, 16854, 70435⟩,
    ⟨0, 11, 0, 70435⟩,
    ⟨0, 9, 0, 70435⟩,
    ⟨0, 3, 0, 70435⟩,
    ⟨0, 7, 0, 70435⟩,
    ⟨0, 5, 0, 70435⟩,
    ⟨1, 3, 16854, 70435⟩,
    ⟨1, 5, 16854, 70435⟩,
    ⟨1, 7, 16854, 70435⟩,
    ⟨1, 9, 16854, 70435⟩,
    ⟨1, 11, 16854, 70435⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 70435, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 240998181299172513779422435255116585927976881871535903662475664884648763794232164569493)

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
