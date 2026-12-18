import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylPresentation
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AACommutator

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl.Universal

open AlgebraicAnalysis.Weyl
open AlgebraicAnalysis

noncomputable section

variable {k ι A : Type*} [Field k] [Ring A] [Algebra k A]

def freeWeylGeneratorMap (z : ι → A) : FreeAlgebra k ι →ₐ[k] A :=
  FreeAlgebra.lift k z

theorem freeWeylGeneratorMap_respects (omega : Matrix ι ι k) (z : ι → A)
    (hz : ∀ i j, AlgebraicAnalysis.ringCommutator (z i) (z j) = algebraMap k A (omega i j)) :
  ∀ ⦃a b : FreeAlgebra k ι⦄,
      freeWeylRelation omega a b →
        freeWeylGeneratorMap z a = freeWeylGeneratorMap z b
  | _, _, ⟨i, j, rfl, rfl⟩ => by
      simp only [freeWeylGeneratorMap, map_sub, map_mul,
        FreeAlgebra.lift_ι_apply, AlgHom.commutes]
      exact hz i j

def freeWeylLift (omega : Matrix ι ι k) (z : ι → A)
    (hz : ∀ i j, AlgebraicAnalysis.ringCommutator (z i) (z j) = algebraMap k A (omega i j)) :
    FreeWeyl k ι omega →ₐ[k] A :=
  RingQuot.liftAlgHom k
    ⟨freeWeylGeneratorMap z, freeWeylGeneratorMap_respects omega z hz⟩

@[simp] theorem freeWeylLift_generator (omega : Matrix ι ι k) (z : ι → A)
    (hz : ∀ i j, AlgebraicAnalysis.ringCommutator (z i) (z j) = algebraMap k A (omega i j)) (i : ι) :
    freeWeylLift omega z hz (freeWeylGenerator omega i) = z i := by
  simp [freeWeylLift, freeWeylGenerator, freeWeylGeneratorMap,
    RingQuot.liftAlgHom_mkAlgHom_apply]

theorem freeWeyl_algHom_ext (omega : Matrix ι ι k)
    (f g : FreeWeyl k ι omega →ₐ[k] A)
    (h : ∀ i, f (freeWeylGenerator omega i) =
      g (freeWeylGenerator omega i)) : f = g := by
  apply RingQuot.ringQuot_ext' k
  apply FreeAlgebra.hom_ext
  funext i
  exact h i

end
end AlgebraicAnalysis.Weyl.Universal
