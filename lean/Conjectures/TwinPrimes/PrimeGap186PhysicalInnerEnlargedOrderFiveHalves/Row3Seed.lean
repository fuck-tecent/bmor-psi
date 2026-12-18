import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row3Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row3
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89713⟩,
    ⟨1, 0, 202, 89713⟩,
    ⟨0, 2, 0, 89713⟩,
    ⟨1, 2, 202, 89713⟩,
    ⟨0, 4, 0, 89713⟩,
    ⟨1, 4, 202, 89713⟩,
    ⟨0, 6, 0, 89713⟩,
    ⟨1, 6, 202, 89713⟩,
    ⟨0, 8, 0, 89713⟩,
    ⟨1, 8, 202, 89713⟩,
    ⟨0, 10, 0, 89713⟩,
    ⟨1, 10, 202, 89713⟩,
    ⟨0, 12, 0, 89713⟩,
    ⟨1, 12, 202, 89713⟩,
    ⟨0, 11, 0, 89713⟩,
    ⟨0, 9, 0, 89713⟩,
    ⟨0, 3, 0, 89713⟩,
    ⟨0, 7, 0, 89713⟩,
    ⟨0, 5, 0, 89713⟩,
    ⟨1, 3, 202, 89713⟩,
    ⟨1, 5, 202, 89713⟩,
    ⟨1, 7, 202, 89713⟩,
    ⟨1, 9, 202, 89713⟩,
    ⟨1, 11, 202, 89713⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89713, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 59341902879184949985273468477769496942274923050822543355384575697022840251718)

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
