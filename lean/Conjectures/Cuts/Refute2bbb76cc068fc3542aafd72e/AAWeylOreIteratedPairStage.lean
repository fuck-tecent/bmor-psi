import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylOrePairStage

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl.Ore.IteratedPairStage

open AlgebraicAnalysis.Weyl.Ore.PairStage

noncomputable section

universe u

structure RingStage where

  carrier : Type u

  ring : Ring carrier

variable (B : Type u) [Ring B]

def iteratedPairData : Nat → RingStage
  | 0 => ⟨B, inferInstance⟩
  | n + 1 =>
      let previous := iteratedPairData n
      letI : Ring previous.carrier := previous.ring
      ⟨PairStage (B := previous.carrier), inferInstance⟩

def IteratedPairStage (n : Nat) : Type u :=
  (iteratedPairData B n).carrier

instance iteratedPairStageRing (n : Nat) : Ring (IteratedPairStage (B := B) n) :=
  (iteratedPairData B n).ring

theorem iteratedPairStage_zero : IteratedPairStage (B := B) 0 = B := rfl

theorem iteratedPairStage_succ (n : Nat) :
    IteratedPairStage (B := B) (n + 1) =
      PairStage (B := IteratedPairStage (B := B) n) := rfl

def stageEmbedding (n : Nat) :
    IteratedPairStage (B := B) n →+* IteratedPairStage (B := B) (n + 1) :=
  pairCoefficient (B := IteratedPairStage (B := B) n)

def stageCoordinate (n : Nat) : IteratedPairStage (B := B) (n + 1) :=
  pairCoordinate (B := IteratedPairStage (B := B) n)

def stageMomentum (n : Nat) : IteratedPairStage (B := B) (n + 1) :=
  pairMomentum (B := IteratedPairStage (B := B) n)

theorem stageCoordinate_mul_embedding (n : Nat)
    (b : IteratedPairStage (B := B) n) :
    stageCoordinate B n * stageEmbedding B n b =
      stageEmbedding B n b * stageCoordinate B n :=
  pairCoordinate_mul_coefficient b

theorem stageMomentum_mul_embedding (n : Nat)
    (b : IteratedPairStage (B := B) n) :
    stageMomentum B n * stageEmbedding B n b =
      stageEmbedding B n b * stageMomentum B n :=
  pairMomentum_mul_coefficient b

theorem stageMomentum_mul_coordinate (n : Nat) :
    stageMomentum B n * stageCoordinate B n =
      stageCoordinate B n * stageMomentum B n + 1 :=
  pairMomentum_mul_coordinate

end

end AlgebraicAnalysis.Weyl.Ore.IteratedPairStage
