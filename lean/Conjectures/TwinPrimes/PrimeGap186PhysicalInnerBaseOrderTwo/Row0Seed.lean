import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderTwo.Row0Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderTwo.Row0
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 84903⟩,
    ⟨1, 0, 2331, 84903⟩,
    ⟨0, 2, 0, 84903⟩,
    ⟨1, 2, 2331, 84903⟩,
    ⟨0, 4, 0, 84903⟩,
    ⟨1, 4, 2331, 84903⟩,
    ⟨0, 6, 0, 84903⟩,
    ⟨1, 6, 2331, 84903⟩,
    ⟨0, 8, 0, 84903⟩,
    ⟨1, 8, 2331, 84903⟩,
    ⟨0, 10, 0, 84903⟩,
    ⟨1, 10, 2331, 84903⟩,
    ⟨0, 12, 0, 84903⟩,
    ⟨1, 12, 2331, 84903⟩,
    ⟨0, 11, 0, 84903⟩,
    ⟨0, 9, 0, 84903⟩,
    ⟨0, 3, 0, 84903⟩,
    ⟨0, 7, 0, 84903⟩,
    ⟨0, 5, 0, 84903⟩,
    ⟨1, 3, 2331, 84903⟩,
    ⟨1, 5, 2331, 84903⟩,
    ⟨1, 7, 2331, 84903⟩,
    ⟨1, 9, 2331, 84903⟩,
    ⟨1, 11, 2331, 84903⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 84903, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 25076331647815581242137609786089579060344601499689388525766364061346848412599267)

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
