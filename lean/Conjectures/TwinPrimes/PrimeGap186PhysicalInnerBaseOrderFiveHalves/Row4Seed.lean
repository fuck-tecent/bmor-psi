import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.FastProfile
import Conjectures.TwinPrimes.PrimeGap186PhysicalInnerBaseOrderFiveHalves.Row4Pair
open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols
open Physical186.Coarse

namespace Inner186BaseOrderFiveHalves.Row4
noncomputable section

def inputs : List RankAtom :=
  [⟨0, 0, 0, 81397⟩,
    ⟨1, 0, 8128, 81397⟩,
    ⟨0, 2, 0, 81397⟩,
    ⟨1, 2, 8128, 81397⟩,
    ⟨0, 4, 0, 81397⟩,
    ⟨1, 4, 8128, 81397⟩,
    ⟨0, 6, 0, 81397⟩,
    ⟨1, 6, 8128, 81397⟩,
    ⟨0, 8, 0, 81397⟩,
    ⟨1, 8, 8128, 81397⟩,
    ⟨0, 10, 0, 81397⟩,
    ⟨1, 10, 8128, 81397⟩,
    ⟨0, 12, 0, 81397⟩,
    ⟨1, 12, 8128, 81397⟩,
    ⟨0, 11, 0, 81397⟩,
    ⟨0, 9, 0, 81397⟩,
    ⟨0, 3, 0, 81397⟩,
    ⟨0, 7, 0, 81397⟩,
    ⟨0, 5, 0, 81397⟩,
    ⟨1, 3, 8128, 81397⟩,
    ⟨1, 5, 8128, 81397⟩,
    ⟨1, 7, 8128, 81397⟩,
    ⟨1, 9, 8128, 81397⟩,
    ⟨1, 11, 8128, 81397⟩]

def block : Block :=
  ⟨inputs, Physical186.Coarse.Graph.instantiate Physical186.Coarse.Graph.T52.template
    Physical186.Coarse.Graph.T52.constants 81397, Physical186.Coarse.Graph.T52.faceUses⟩

def x : Piece := (block, 128391289750465853000845187665323301503102889636713567703503091630955667678952527657010)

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
