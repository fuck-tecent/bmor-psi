import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row1Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row1
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 82531⟩,
    ⟨1, 0, 4703, 82531⟩,
    ⟨0, 2, 0, 82531⟩,
    ⟨1, 2, 4703, 82531⟩,
    ⟨0, 4, 0, 82531⟩,
    ⟨1, 4, 4703, 82531⟩,
    ⟨0, 6, 0, 82531⟩,
    ⟨1, 6, 4703, 82531⟩,
    ⟨0, 8, 0, 82531⟩,
    ⟨1, 8, 4703, 82531⟩,
    ⟨0, 10, 0, 82531⟩,
    ⟨1, 10, 4703, 82531⟩,
    ⟨0, 12, 0, 82531⟩,
    ⟨1, 12, 4703, 82531⟩,
    ⟨0, 11, 0, 82531⟩,
    ⟨0, 9, 0, 82531⟩,
    ⟨0, 3, 0, 82531⟩,
    ⟨0, 7, 0, 82531⟩,
    ⟨0, 5, 0, 82531⟩,
    ⟨1, 3, 4703, 82531⟩,
    ⟨1, 5, 4703, 82531⟩,
    ⟨1, 7, 4703, 82531⟩,
    ⟨1, 9, 4703, 82531⟩,
    ⟨1, 11, 4703, 82531⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 82531, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 1470327842999150760154139505593326983962041162290983354709721605125629318463059746089)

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
