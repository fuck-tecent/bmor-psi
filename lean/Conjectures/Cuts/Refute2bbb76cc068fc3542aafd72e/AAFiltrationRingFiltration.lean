import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.Finiteness.Subalgebra

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis

structure RingFiltration (R A : Type*) [CommRing R] [Ring A] [Algebra R A] where

  F : ℕ → Submodule R A

  mono : Monotone F

  one_mem : (1 : A) ∈ F 0

  mul_le : ∀ i j, F i * F j ≤ F (i + j)

  exhaustive : ⨆ i, F i = ⊤

namespace RingFiltration

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (φ : RingFiltration R A)

theorem mul_mem_add {a b : A} {i j : ℕ} (ha : a ∈ φ.F i) (hb : b ∈ φ.F j) :
    a * b ∈ φ.F (i + j) :=
  φ.mul_le i j (Submodule.mul_mem_mul ha hb)

theorem pow_mem {a : A} {d : ℕ} (ha : a ∈ φ.F d) (n : ℕ) : a ^ n ∈ φ.F (d * n) := by
  induction n with
  | zero => simpa using φ.one_mem
  | succ n ih =>
      have hstep : a ^ n * a ∈ φ.F (d * n + d) := φ.mul_mem_add ih ha
      simpa [pow_succ, Nat.mul_succ] using hstep

def below : ℕ → Submodule R A
  | 0 => ⊥
  | i + 1 => φ.F i

@[simp] theorem below_zero : φ.below 0 = ⊥ := rfl

theorem below_succ (i : ℕ) : φ.below (i + 1) = φ.F i := rfl

def belowInF (i : ℕ) : Submodule R (φ.F i) :=
  (φ.below i).comap (φ.F i).subtype

theorem mem_belowInF {i : ℕ} {x : φ.F i} : x ∈ φ.belowInF i ↔ (x : A) ∈ φ.below i :=
  Iff.rfl

abbrev GradedQuotient (i : ℕ) : Type _ := φ.F i ⧸ φ.belowInF i

theorem below_mul_le (i j : ℕ) : φ.below i * φ.F j ≤ φ.below (i + j) := by
  cases i with
  | zero => simp
  | succ n =>
      have heq : n + 1 + j = n + j + 1 := by omega
      rw [below_succ, heq, below_succ]
      exact φ.mul_le n j

theorem mul_below_le (i j : ℕ) : φ.F i * φ.below j ≤ φ.below (i + j) := by
  cases j with
  | zero => simp
  | succ n =>
      have heq : i + (n + 1) = i + n + 1 := by omega
      rw [below_succ, heq, below_succ]
      exact φ.mul_le i n

def repMul (i j : ℕ) : φ.F i →ₗ[R] φ.F j →ₗ[R] φ.GradedQuotient (i + j) :=
  LinearMap.mk₂' R R
    (fun a b => Submodule.Quotient.mk
      ⟨(a : A) * (b : A), φ.mul_mem_add a.2 b.2⟩)
    (fun a₁ a₂ b => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      exact Subtype.ext (by simp [add_mul]))
    (fun c a b => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      exact Subtype.ext (by simp))
    (fun a b₁ b₂ => by
      rw [← Submodule.Quotient.mk_add]
      congr 1
      exact Subtype.ext (by simp [mul_add]))
    (fun c a b => by
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      exact Subtype.ext (by simp))

theorem repMul_apply (i j : ℕ) (a : φ.F i) (b : φ.F j) :
    φ.repMul i j a b =
      Submodule.Quotient.mk (p := φ.belowInF (i + j))
        ⟨(a : A) * (b : A), φ.mul_mem_add a.2 b.2⟩ :=
  rfl

theorem belowInF_le_repMul_ker (i j : ℕ) :
    φ.belowInF i ≤ (φ.repMul i j).ker := by
  intro x hx
  have hx' : (x : A) ∈ φ.below i := φ.mem_belowInF.1 hx
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun y => ?_)
  show Submodule.Quotient.mk (p := φ.belowInF (i + j)) _ = (0 : φ.GradedQuotient (i + j))
  rw [Submodule.Quotient.mk_eq_zero]
  exact φ.mem_belowInF.2 (φ.below_mul_le i j (Submodule.mul_mem_mul hx' y.2))

theorem belowInF_le_repMul_flip_ker (i j : ℕ) :
    φ.belowInF j ≤ (φ.repMul i j).flip.ker := by
  intro y hy
  have hy' : (y : A) ∈ φ.below j := φ.mem_belowInF.1 hy
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun x => ?_)
  show Submodule.Quotient.mk (p := φ.belowInF (i + j)) _ = (0 : φ.GradedQuotient (i + j))
  rw [Submodule.Quotient.mk_eq_zero]
  exact φ.mem_belowInF.2 (φ.mul_below_le i j (Submodule.mul_mem_mul x.2 hy'))

def gradedMul (i j : ℕ) :
    φ.GradedQuotient i →ₗ[R] φ.GradedQuotient j →ₗ[R] φ.GradedQuotient (i + j) :=
  LinearMap.liftQ₂ (φ.belowInF i) (φ.belowInF j) (φ.repMul i j)
    (φ.belowInF_le_repMul_ker i j) (φ.belowInF_le_repMul_flip_ker i j)

@[simp] theorem gradedMul_mk (i j : ℕ) (a : φ.F i) (b : φ.F j) :
    φ.gradedMul i j (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) =
      Submodule.Quotient.mk (p := φ.belowInF (i + j))
        ⟨(a : A) * (b : A), φ.mul_mem_add a.2 b.2⟩ :=
  rfl

theorem exists_mem_of_directed (a : A) : ∃ i, a ∈ φ.F i := by
  have ha : a ∈ (⊤ : Submodule R A) := Submodule.mem_top
  rw [← φ.exhaustive] at ha
  exact (Submodule.mem_iSup_of_directed φ.F φ.mono.directed_le).mp ha

open scoped Classical

noncomputable def order {a : A} (_ha : a ≠ 0) : ℕ :=
  Nat.find (φ.exists_mem_of_directed a)

theorem mem_order {a : A} (ha : a ≠ 0) : a ∈ φ.F (φ.order ha) :=
  Nat.find_spec (φ.exists_mem_of_directed a)

theorem order_le {a : A} (ha : a ≠ 0) {i : ℕ} (hi : a ∈ φ.F i) : φ.order ha ≤ i :=
  Nat.find_min' (φ.exists_mem_of_directed a) hi

theorem order_mul_le {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 0) :
    φ.order hab ≤ φ.order ha + φ.order hb :=
  φ.order_le hab (φ.mul_mem_add (φ.mem_order ha) (φ.mem_order hb))

theorem order_add_le {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) :
    φ.order hab ≤ max (φ.order ha) (φ.order hb) := by
  refine φ.order_le hab (add_mem ?_ ?_)
  · exact φ.mono (le_max_left _ _) (φ.mem_order ha)
  · exact φ.mono (le_max_right _ _) (φ.mem_order hb)

def Separated (φ : RingFiltration R A) : Prop :=
  ∀ i, φ.F i = φ.F (i + 1) → ∀ j, i ≤ j → φ.F j = φ.F i

theorem finite_sup {p q : Submodule R A} (hp : Module.Finite R p) (hq : Module.Finite R q) :
    Module.Finite R (↥(p ⊔ q)) :=
  Module.Finite.iff_fg.mpr
    (Submodule.FG.sup (Module.Finite.iff_fg.mp hp) (Module.Finite.iff_fg.mp hq))

theorem finite_mul {p q : Submodule R A} (hp : Module.Finite R p) (hq : Module.Finite R q) :
    Module.Finite R (p * q) :=
  Module.Finite.iff_fg.mpr
    (Submodule.FG.mul (Module.Finite.iff_fg.mp hp) (Module.Finite.iff_fg.mp hq))

class IsGoodFiltration (φ : RingFiltration R A) : Prop where

  finite : ∀ i, Module.Finite R (φ.F i)

theorem IsGoodFiltration.finite_sup [h : φ.IsGoodFiltration] (i j : ℕ) :
    Module.Finite R (↥(φ.F i ⊔ φ.F j)) :=
  RingFiltration.finite_sup (h.finite i) (h.finite j)

theorem IsGoodFiltration.finite_mul [h : φ.IsGoodFiltration] (i j : ℕ) :
    Module.Finite R (φ.F i * φ.F j) :=
  RingFiltration.finite_mul (h.finite i) (h.finite j)

end RingFiltration

end AlgebraicAnalysis
