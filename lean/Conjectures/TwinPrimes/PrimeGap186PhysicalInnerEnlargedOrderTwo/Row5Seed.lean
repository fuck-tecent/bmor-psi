import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row5Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row5
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 67064⟩,
    ⟨1, 0, 20225, 67064⟩,
    ⟨0, 2, 0, 67064⟩,
    ⟨1, 2, 20225, 67064⟩,
    ⟨0, 4, 0, 67064⟩,
    ⟨1, 4, 20225, 67064⟩,
    ⟨0, 6, 0, 67064⟩,
    ⟨1, 6, 20225, 67064⟩,
    ⟨0, 8, 0, 67064⟩,
    ⟨1, 8, 20225, 67064⟩,
    ⟨0, 10, 0, 67064⟩,
    ⟨1, 10, 20225, 67064⟩,
    ⟨0, 12, 0, 67064⟩,
    ⟨1, 12, 20225, 67064⟩,
    ⟨0, 11, 0, 67064⟩,
    ⟨0, 9, 0, 67064⟩,
    ⟨0, 3, 0, 67064⟩,
    ⟨0, 7, 0, 67064⟩,
    ⟨0, 5, 0, 67064⟩,
    ⟨1, 3, 20225, 67064⟩,
    ⟨1, 5, 20225, 67064⟩,
    ⟨1, 7, 20225, 67064⟩,
    ⟨1, 9, 20225, 67064⟩,
    ⟨1, 11, 20225, 67064⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 67064, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 370699275291244351582273532231992407668231177032558011656908969262665062946289139010452)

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
