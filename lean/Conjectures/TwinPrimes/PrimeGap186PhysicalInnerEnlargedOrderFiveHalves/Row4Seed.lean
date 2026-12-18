import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row4Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row4
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89106⟩,
    ⟨1, 0, 809, 89106⟩,
    ⟨0, 2, 0, 89106⟩,
    ⟨1, 2, 809, 89106⟩,
    ⟨0, 4, 0, 89106⟩,
    ⟨1, 4, 809, 89106⟩,
    ⟨0, 6, 0, 89106⟩,
    ⟨1, 6, 809, 89106⟩,
    ⟨0, 8, 0, 89106⟩,
    ⟨1, 8, 809, 89106⟩,
    ⟨0, 10, 0, 89106⟩,
    ⟨1, 10, 809, 89106⟩,
    ⟨0, 12, 0, 89106⟩,
    ⟨1, 12, 809, 89106⟩,
    ⟨0, 11, 0, 89106⟩,
    ⟨0, 9, 0, 89106⟩,
    ⟨0, 3, 0, 89106⟩,
    ⟨0, 7, 0, 89106⟩,
    ⟨0, 5, 0, 89106⟩,
    ⟨1, 3, 809, 89106⟩,
    ⟨1, 5, 809, 89106⟩,
    ⟨1, 7, 809, 89106⟩,
    ⟨1, 9, 809, 89106⟩,
    ⟨1, 11, 809, 89106⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89106, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 133276076958169477835778117728761001329371548491191613765371915909707034663696)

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
