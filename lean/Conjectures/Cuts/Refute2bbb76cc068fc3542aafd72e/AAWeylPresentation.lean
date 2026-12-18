import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.SymplecticGroup
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AACommutator

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl

variable {k ι : Type*} [Field k]

def freeWeylRelation (omega : Matrix ι ι k)
    (a b : FreeAlgebra k ι) : Prop :=
  ∃ i j,
    a = FreeAlgebra.ι k i * FreeAlgebra.ι k j -
      FreeAlgebra.ι k j * FreeAlgebra.ι k i ∧
    b = algebraMap k (FreeAlgebra k ι) (omega i j)

abbrev FreeWeyl (k : Type*) [Field k] (ι : Type*)
    (omega : Matrix ι ι k) := RingQuot (freeWeylRelation omega)

def freeWeylGenerator (omega : Matrix ι ι k) (i : ι) : FreeWeyl k ι omega :=
  RingQuot.mkAlgHom k (freeWeylRelation omega) (FreeAlgebra.ι k i)

abbrev PhaseVar (n : ℕ) := Fin n ⊕ Fin n

abbrev relation {n : ℕ}
    (omega : Matrix (PhaseVar n) (PhaseVar n) k)
    (a b : FreeAlgebra k (PhaseVar n)) : Prop :=
  freeWeylRelation omega a b

abbrev WeylAlg (k : Type*) [Field k] (n : ℕ) :=
  FreeWeyl k (PhaseVar n) (Matrix.J (Fin n) k)

abbrev generator (k : Type*) [Field k] (n : ℕ) (i : PhaseVar n) : WeylAlg k n :=
  freeWeylGenerator (Matrix.J (Fin n) k) i

def oldIndex {n : ℕ} : PhaseVar n → PhaseVar (n + 1)
  | .inl i => .inl i.succ
  | .inr i => .inr i.succ

@[simp] theorem oldIndex_inl {n : ℕ} (i : Fin n) :
    oldIndex (.inl i) = .inl i.succ := rfl

@[simp] theorem oldIndex_inr {n : ℕ} (i : Fin n) :
    oldIndex (.inr i) = .inr i.succ := rfl

def freeOldMap (k : Type*) [Field k] (n : ℕ) :
    FreeAlgebra k (PhaseVar n) →ₐ[k] FreeAlgebra k (PhaseVar (n + 1)) :=
  FreeAlgebra.lift k (fun i => FreeAlgebra.ι k (oldIndex i))

def freeOrderedMonomial (k : Type*) [Field k] :
    (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → FreeAlgebra k (PhaseVar n)
  | 0, _, _ => 1
  | n + 1, a, p =>
      freeOldMap k n
          (freeOrderedMonomial k n (fun i => a i.succ) (fun i => p i.succ)) *
        FreeAlgebra.ι k (.inl (0 : Fin (n + 1))) ^ a 0 *
        FreeAlgebra.ι k (.inr (0 : Fin (n + 1))) ^ p 0

def orderedMonomial (k : Type*) [Field k] (n : ℕ)
    (a p : Fin n → ℕ) : WeylAlg k n :=
  RingQuot.mkAlgHom k (relation (k := k) (n := n) (Matrix.J (Fin n) k))
    (freeOrderedMonomial k n a p)

def phaseDegree {n : ℕ} (a p : Fin n → ℕ) : ℕ :=
  (∑ i, a i) + ∑ i, p i

theorem freeWeylGenerator_commutator
    (omega : Matrix ι ι k) (i j : ι) :
    ringCommutator (freeWeylGenerator omega i) (freeWeylGenerator omega j) =
      algebraMap k (FreeWeyl k ι omega) (omega i j) := by
  have h := RingQuot.mkAlgHom_rel k
    (show freeWeylRelation omega
      (FreeAlgebra.ι k i * FreeAlgebra.ι k j -
        FreeAlgebra.ι k j * FreeAlgebra.ι k i)
      (algebraMap k (FreeAlgebra k ι) (omega i j)) from ⟨i, j, rfl, rfl⟩)
  simp only [freeWeylGenerator, ringCommutator, RingQuot.mkAlgHom_coe]
  calc
    RingQuot.mkAlgHom k (freeWeylRelation omega) (FreeAlgebra.ι k i) *
          RingQuot.mkAlgHom k (freeWeylRelation omega) (FreeAlgebra.ι k j) -
        RingQuot.mkAlgHom k (freeWeylRelation omega) (FreeAlgebra.ι k j) *
          RingQuot.mkAlgHom k (freeWeylRelation omega) (FreeAlgebra.ι k i) =
      RingQuot.mkAlgHom k (freeWeylRelation omega)
        (FreeAlgebra.ι k i * FreeAlgebra.ι k j -
          FreeAlgebra.ι k j * FreeAlgebra.ι k i) := by
            rw [← map_mul, ← map_mul, ← map_sub]
    _ = RingQuot.mkAlgHom k (freeWeylRelation omega)
        ((algebraMap k (FreeAlgebra k ι)) (omega i j)) := h
    _ = algebraMap k (FreeWeyl k ι omega) (omega i j) := by
      have hmap : algebraMap k (FreeWeyl k ι omega) =
          (RingQuot.mkAlgHom k (freeWeylRelation omega)).toRingHom.comp
            (algebraMap k (FreeAlgebra k ι)) := by
        apply RingHom.ext
        intro c
        change algebraMap k (FreeWeyl k ι omega) c =
          RingQuot.mkAlgHom k (freeWeylRelation omega)
            (algebraMap k (FreeAlgebra k ι) c)
        exact (RingQuot.mkAlgHom k (freeWeylRelation omega)).commutes c |>.symm
      rw [hmap]
      rfl

end AlgebraicAnalysis.Weyl
