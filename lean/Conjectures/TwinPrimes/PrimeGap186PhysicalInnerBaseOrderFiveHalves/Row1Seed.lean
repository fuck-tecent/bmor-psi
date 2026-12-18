import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row1Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row1
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 89338⟩,
    ⟨1, 0, 187, 89338⟩,
    ⟨0, 2, 0, 89338⟩,
    ⟨1, 2, 187, 89338⟩,
    ⟨0, 4, 0, 89338⟩,
    ⟨1, 4, 187, 89338⟩,
    ⟨0, 6, 0, 89338⟩,
    ⟨1, 6, 187, 89338⟩,
    ⟨0, 8, 0, 89338⟩,
    ⟨1, 8, 187, 89338⟩,
    ⟨0, 10, 0, 89338⟩,
    ⟨1, 10, 187, 89338⟩,
    ⟨0, 12, 0, 89338⟩,
    ⟨1, 12, 187, 89338⟩,
    ⟨0, 11, 0, 89338⟩,
    ⟨0, 9, 0, 89338⟩,
    ⟨0, 3, 0, 89338⟩,
    ⟨0, 7, 0, 89338⟩,
    ⟨0, 5, 0, 89338⟩,
    ⟨1, 3, 187, 89338⟩,
    ⟨1, 5, 187, 89338⟩,
    ⟨1, 7, 187, 89338⟩,
    ⟨1, 9, 187, 89338⟩,
    ⟨1, 11, 187, 89338⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 89338, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 3141330753357174405528631117302285141873569231526283246541733687238676090953871455)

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
