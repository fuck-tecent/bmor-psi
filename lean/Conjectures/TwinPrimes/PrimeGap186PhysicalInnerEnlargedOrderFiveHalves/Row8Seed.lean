import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderFiveHalves.Row8Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186EnlargedOrderFiveHalves.Row8
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 78211⟩,
    ⟨1, 0, 11704, 78211⟩,
    ⟨0, 2, 0, 78211⟩,
    ⟨1, 2, 11704, 78211⟩,
    ⟨0, 4, 0, 78211⟩,
    ⟨1, 4, 11704, 78211⟩,
    ⟨0, 6, 0, 78211⟩,
    ⟨1, 6, 11704, 78211⟩,
    ⟨0, 8, 0, 78211⟩,
    ⟨1, 8, 11704, 78211⟩,
    ⟨0, 10, 0, 78211⟩,
    ⟨1, 10, 11704, 78211⟩,
    ⟨0, 12, 0, 78211⟩,
    ⟨1, 12, 11704, 78211⟩,
    ⟨0, 11, 0, 78211⟩,
    ⟨0, 9, 0, 78211⟩,
    ⟨0, 3, 0, 78211⟩,
    ⟨0, 7, 0, 78211⟩,
    ⟨0, 5, 0, 78211⟩,
    ⟨1, 3, 11704, 78211⟩,
    ⟨1, 5, 11704, 78211⟩,
    ⟨1, 7, 11704, 78211⟩,
    ⟨1, 9, 11704, 78211⟩,
    ⟨1, 11, 11704, 78211⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 78211, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 139215053276592349819065376035783930085607356034522287636403415175552705728073657710380)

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
