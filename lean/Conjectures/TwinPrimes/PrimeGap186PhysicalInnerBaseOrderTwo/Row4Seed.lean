import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row4Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row4
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 67009⟩,
    ⟨1, 0, 20225, 67009⟩,
    ⟨0, 2, 0, 67009⟩,
    ⟨1, 2, 20225, 67009⟩,
    ⟨0, 4, 0, 67009⟩,
    ⟨1, 4, 20225, 67009⟩,
    ⟨0, 6, 0, 67009⟩,
    ⟨1, 6, 20225, 67009⟩,
    ⟨0, 8, 0, 67009⟩,
    ⟨1, 8, 20225, 67009⟩,
    ⟨0, 10, 0, 67009⟩,
    ⟨1, 10, 20225, 67009⟩,
    ⟨0, 12, 0, 67009⟩,
    ⟨1, 12, 20225, 67009⟩,
    ⟨0, 11, 0, 67009⟩,
    ⟨0, 9, 0, 67009⟩,
    ⟨0, 3, 0, 67009⟩,
    ⟨0, 7, 0, 67009⟩,
    ⟨0, 5, 0, 67009⟩,
    ⟨1, 3, 20225, 67009⟩,
    ⟨1, 5, 20225, 67009⟩,
    ⟨1, 7, 20225, 67009⟩,
    ⟨1, 9, 20225, 67009⟩,
    ⟨1, 11, 20225, 67009⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 67009, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 413684268377355280365655628457091564185045339213669826388964098753489959391015122792850)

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
