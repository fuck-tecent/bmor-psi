import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row2Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row2
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 88585⟩,
    ⟨1, 0, 940, 88585⟩,
    ⟨0, 2, 0, 88585⟩,
    ⟨1, 2, 940, 88585⟩,
    ⟨0, 4, 0, 88585⟩,
    ⟨1, 4, 940, 88585⟩,
    ⟨0, 6, 0, 88585⟩,
    ⟨1, 6, 940, 88585⟩,
    ⟨0, 8, 0, 88585⟩,
    ⟨1, 8, 940, 88585⟩,
    ⟨0, 10, 0, 88585⟩,
    ⟨1, 10, 940, 88585⟩,
    ⟨0, 12, 0, 88585⟩,
    ⟨1, 12, 940, 88585⟩,
    ⟨0, 11, 0, 88585⟩,
    ⟨0, 9, 0, 88585⟩,
    ⟨0, 3, 0, 88585⟩,
    ⟨0, 7, 0, 88585⟩,
    ⟨0, 5, 0, 88585⟩,
    ⟨1, 3, 940, 88585⟩,
    ⟨1, 5, 940, 88585⟩,
    ⟨1, 7, 940, 88585⟩,
    ⟨1, 9, 940, 88585⟩,
    ⟨1, 11, 940, 88585⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 88585, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 29014810937911566960565138544162205787848216665578804725117211515582341713466973468)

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
