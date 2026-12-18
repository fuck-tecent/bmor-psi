import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAOreAssociativity
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAOreRightPBW
import Mathlib.LinearAlgebra.Basis.Basic
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylOreScalarAlgebra

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl.Ore.PairStage

open AlgebraicAnalysis
open AlgebraicAnalysis.OreAssociativity
open AlgebraicAnalysis.OreRightPBW
open AlgebraicAnalysis.Weyl.Ore.CoordinateStage

noncomputable section

variable {B : Type*} [Ring B]

abbrev PairStage :=
  NormalOre (coordinateDerivation :
    OreDivisionDerivation (CoordinateStage (B := B)))

abbrev innerD : OreDivisionDerivation B := zeroDerivation

abbrev outerD : OreDivisionDerivation (CoordinateStage (B := B)) :=
  coordinateDerivation

def pairCoefficient : B →+* PairStage (B := B) :=
  (normalCoefficient outerD).comp (normalCoefficient innerD)

def pairCoordinate : PairStage (B := B) :=
  normalCoefficient outerD (normalVariable innerD)

def pairMomentum : PairStage (B := B) :=
  normalVariable outerD

def pairStageRightOrePBWBasis [Nontrivial B] :
    Module.Basis ℕ (CoordinateStage (B := B))ᵐᵒᵖ (PairStage (B := B)) :=
  rightOrePBWBasis coordinateDerivation

theorem pairCoordinate_mul_coefficient (b : B) :
    pairCoordinate * pairCoefficient b = pairCoefficient b * pairCoordinate := by
  change
    normalCoefficient outerD (normalVariable innerD) *
        normalCoefficient outerD (normalCoefficient innerD b) =
      normalCoefficient outerD (normalCoefficient innerD b) *
        normalCoefficient outerD (normalVariable innerD)
  rw [← (normalCoefficient outerD).map_mul,
    ← (normalCoefficient outerD).map_mul]
  congr 1
  have h := normalVariable_mul_coefficient innerD b
  rw [zeroDerivation_apply, map_zero, add_zero] at h
  exact h

theorem pairMomentum_mul_coefficient (b : B) :
    pairMomentum * pairCoefficient b = pairCoefficient b * pairMomentum := by
  change
    normalVariable outerD * normalCoefficient outerD (normalCoefficient innerD b) =
      normalCoefficient outerD (normalCoefficient innerD b) * normalVariable outerD
  have h := normalVariable_mul_coefficient outerD (normalCoefficient innerD b)
  rw [coordinateDerivation_coefficient, map_zero, add_zero] at h
  exact h

theorem pairMomentum_mul_coordinate :
    pairMomentum (B := B) * pairCoordinate =
      pairCoordinate * pairMomentum + 1 := by
  change
    normalVariable outerD * normalCoefficient outerD (normalVariable innerD) =
      normalCoefficient outerD (normalVariable innerD) * normalVariable outerD + 1
  have h := normalVariable_mul_coefficient outerD
    (normalVariable innerD : CoordinateStage (B := B))
  rw [coordinateDerivation_variable, map_one] at h
  exact h

theorem pairCoordinate_commutator_momentum :
    pairCoordinate (B := B) * pairMomentum - pairMomentum * pairCoordinate = -1 := by
  rw [pairMomentum_mul_coordinate]
  noncomm_ring

section Scalars

variable {k : Type*} [CommRing k] [Algebra k B]

def coordinateStageAlgebra : Algebra k (CoordinateStage (B := B)) :=
  AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra.normalOreAlgebra innerD fun c => by
    exact zeroDerivation_apply (algebraMap k B c)

theorem coordinateDerivation_algebraMap (c : k) :
    @coordinateDerivation B _
      (@algebraMap k (CoordinateStage (B := B)) _ _ coordinateStageAlgebra c) = 0 := by
  change coordinateDerivation
    (normalCoefficient innerD (algebraMap k B c)) = 0
  exact coordinateDerivation_coefficient (algebraMap k B c)

def pairStageAlgebra : Algebra k (PairStage (B := B)) := by
  letI : Algebra k (CoordinateStage (B := B)) := coordinateStageAlgebra
  exact AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra.normalOreAlgebra outerD
    coordinateDerivation_algebraMap

theorem pairStageAlgebra_algebraMap :
    @algebraMap k (PairStage (B := B)) _ _ pairStageAlgebra =
      (pairCoefficient (B := B)).comp (algebraMap k B) := rfl

end Scalars

end
end AlgebraicAnalysis.Weyl.Ore.PairStage
