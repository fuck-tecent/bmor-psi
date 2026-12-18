import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row9Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row9
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 75870⟩,
    ⟨1, 0, 14045, 75870⟩,
    ⟨0, 2, 0, 75870⟩,
    ⟨1, 2, 14045, 75870⟩,
    ⟨0, 4, 0, 75870⟩,
    ⟨1, 4, 14045, 75870⟩,
    ⟨0, 6, 0, 75870⟩,
    ⟨1, 6, 14045, 75870⟩,
    ⟨0, 8, 0, 75870⟩,
    ⟨1, 8, 14045, 75870⟩,
    ⟨0, 10, 0, 75870⟩,
    ⟨1, 10, 14045, 75870⟩,
    ⟨0, 12, 0, 75870⟩,
    ⟨1, 12, 14045, 75870⟩,
    ⟨0, 11, 0, 75870⟩,
    ⟨0, 9, 0, 75870⟩,
    ⟨0, 3, 0, 75870⟩,
    ⟨0, 7, 0, 75870⟩,
    ⟨0, 5, 0, 75870⟩,
    ⟨1, 3, 14045, 75870⟩,
    ⟨1, 5, 14045, 75870⟩,
    ⟨1, 7, 14045, 75870⟩,
    ⟨1, 9, 14045, 75870⟩,
    ⟨1, 11, 14045, 75870⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 75870, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 1287964854018806894258282687877687826662391252053439225069416907293422452102709199738116)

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
