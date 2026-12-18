import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row7Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row7
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 81787⟩,
    ⟨1, 0, 8128, 81787⟩,
    ⟨0, 2, 0, 81787⟩,
    ⟨1, 2, 8128, 81787⟩,
    ⟨0, 4, 0, 81787⟩,
    ⟨1, 4, 8128, 81787⟩,
    ⟨0, 6, 0, 81787⟩,
    ⟨1, 6, 8128, 81787⟩,
    ⟨0, 8, 0, 81787⟩,
    ⟨1, 8, 8128, 81787⟩,
    ⟨0, 10, 0, 81787⟩,
    ⟨1, 10, 8128, 81787⟩,
    ⟨0, 12, 0, 81787⟩,
    ⟨1, 12, 8128, 81787⟩,
    ⟨0, 11, 0, 81787⟩,
    ⟨0, 9, 0, 81787⟩,
    ⟨0, 3, 0, 81787⟩,
    ⟨0, 7, 0, 81787⟩,
    ⟨0, 5, 0, 81787⟩,
    ⟨1, 3, 8128, 81787⟩,
    ⟨1, 5, 8128, 81787⟩,
    ⟨1, 7, 8128, 81787⟩,
    ⟨1, 9, 8128, 81787⟩,
    ⟨1, 11, 8128, 81787⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 81787, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 49290631411840499932097571191570054434345696210838986482626190270969505344467914592552)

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
