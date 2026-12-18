import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerEnlargedOrderTwo.Row3Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace InnerEnlarged186.Row3
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 75585⟩,
    ⟨1, 0, 11704, 75585⟩,
    ⟨0, 2, 0, 75585⟩,
    ⟨1, 2, 11704, 75585⟩,
    ⟨0, 4, 0, 75585⟩,
    ⟨1, 4, 11704, 75585⟩,
    ⟨0, 6, 0, 75585⟩,
    ⟨1, 6, 11704, 75585⟩,
    ⟨0, 8, 0, 75585⟩,
    ⟨1, 8, 11704, 75585⟩,
    ⟨0, 10, 0, 75585⟩,
    ⟨1, 10, 11704, 75585⟩,
    ⟨0, 12, 0, 75585⟩,
    ⟨1, 12, 11704, 75585⟩,
    ⟨0, 11, 0, 75585⟩,
    ⟨0, 9, 0, 75585⟩,
    ⟨0, 3, 0, 75585⟩,
    ⟨0, 7, 0, 75585⟩,
    ⟨0, 5, 0, 75585⟩,
    ⟨1, 3, 11704, 75585⟩,
    ⟨1, 5, 11704, 75585⟩,
    ⟨1, 7, 11704, 75585⟩,
    ⟨1, 9, 11704, 75585⟩,
    ⟨1, 11, 11704, 75585⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 75585, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 97170560682806690476096346081166937467205617541798905488484117659836363502137009438950)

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
