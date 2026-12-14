import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part058Perfect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part069Connectivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part040Analytic

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Paths.Quotient
section

/-!
# Intrinsic path lattice quotients

We justify the Betti model by finite word matrices. For loops this is a
group algebra modulo a power of its augmentation ideal; for paths it
is a quotient of the free module on path classes. For paths we check
that it does not matter whether we mod out on the right or on the left.
The coordinate presentations send each path to `PathBasis.betti`, so
composition in these presentations is just multiplication.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series

variable {C : Type*} [TopologicalSpace C] {x y z : C} {α : Type*} {n : ℕ}

/-- Group algebra of loops. -/
abbrev LoopAlgebra (R : Type*) [CommRing R] (x : C) :=
  MonoidAlgebra R (BasedLoop C x)

variable {R : Type*} [CommRing R]

namespace LoopAlgebra

/-- Loop as an element of the group algebra. -/
def of (R : Type*) [CommRing R] (x : C) :
    BasedLoop C x →* LoopAlgebra R x :=
  MonoidAlgebra.of R _

def augmentation : LoopAlgebra R x →ₐ[R] R :=
  Bialgebra.counitAlgHom R _

@[simp] theorem augmentation_of (p : BasedLoop C x) :
    augmentation (of R x p) = 1 := by
  simp [augmentation, of, MonoidAlgebra.of_apply]

theorem alg_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : LoopAlgebra R x →ₐ[R] S}
    (h : ∀ p, f (of R x p) = g (of R x p)) : f = g := by
  apply (MonoidAlgebra.lift R S _).symm.injective
  exact MonoidHom.ext h

/-- Augmentation ideal. -/
abbrev I (R : Type*) [CommRing R] (x : C) : Ideal (LoopAlgebra R x) :=
  RingHom.ker augmentation

theorem of_sub_mem (p : BasedLoop C x) :
    of R x p - 1 ∈ I R x := by
  rw [I, RingHom.mem_ker]; simp

end LoopAlgebra

/-- Intrinsic Betti loop ring. -/
abbrev LoopRing (R : Type*) [CommRing R] (x : C) (n : ℕ) :=
  LoopAlgebra R x ⧸ (LoopAlgebra.I R x ^ (n+1))

namespace LoopRing

def project (n : ℕ) : LoopAlgebra R x →ₐ[R] LoopRing R x n := Ideal.Quotient.mkₐ R _

theorem project_surjective (n : ℕ) :
    Function.Surjective (project n : LoopAlgebra R x → _) :=
  Ideal.Quotient.mkₐ_surjective R _

theorem project_eq_zero (u : LoopAlgebra R x) :
    project n u = 0 ↔ u ∈ LoopAlgebra.I R x ^ (n+1) :=
  Ideal.Quotient.eq_zero_iff_mem

def of (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    BasedLoop C x →* LoopRing R x n :=
  (project n).toMonoidHom.comp (LoopAlgebra.of R x)

@[simp] theorem project_of (p : BasedLoop C x) :
    project n (LoopAlgebra.of R x p) = of R x n p := rfl

theorem alg_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : LoopRing R x n →ₐ[R] S}
    (h : ∀ p, f (of R x n p) = g (of R x n p)) : f = g := by
  have he : f.comp (project n) = g.comp (project n) :=
    LoopAlgebra.alg_ext (by simp [h])
  exact AlgHom.ext fun u => by
    obtain ⟨v,rfl⟩ := project_surjective _ u
    exact DFunLike.congr_fun he v

theorem prod_eq_zero (p : α → BasedLoop C x) (l : List α) (hl : n < l.length) :
    (l.map (fun i => of R x n (p i) - 1)).prod = 0 := by
  suffices h : (l.map (fun i => LoopAlgebra.of R x (p i) - 1)).prod ∈
      LoopAlgebra.I R x ^ l.length by
    simpa [map_list_prod, Function.comp_def] using
      (project_eq_zero (n := n) _).mpr (Ideal.pow_le_pow_right hl h)
  clear hl
  induction l with
  | nil => simp [Submodule.pow_zero]
  | cons _ _ ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Ideal.IsTwoSided.pow_succ]
    exact Ideal.mul_mem_mul (LoopAlgebra.of_sub_mem _) ih

end LoopRing

namespace PathBasis

variable (b : PathBasis C α)

def loopBetti (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopAlgebra R x →ₐ[R] TWords R α n :=
  MonoidAlgebra.lift R _ _ ((b.bettiSeries R n).loopHom x)

@[simp] theorem loopBetti_of (p : BasedLoop C x) :
    b.loopBetti R x n (LoopAlgebra.of R x p) = b.betti R n p :=
  MonoidAlgebra.lift_of _ _

@[simp] theorem aug_loopBetti (u : LoopAlgebra R x) :
    aug (b.loopBetti R x n u) = LoopAlgebra.augmentation u :=
  DFunLike.congr_fun (f := aug.comp (b.loopBetti R x n))
    (LoopAlgebra.alg_ext (by simp)) u

theorem orderGE_loopBetti (n : ℕ) {u : LoopAlgebra R x} {m : ℕ}
    (h : u ∈ LoopAlgebra.I R x ^ m) : (b.loopBetti R x n u).OrderGE m := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    rw [Ideal.IsTwoSided.pow_succ] at h
    refine Submodule.mul_induction_on h ?_ ?_
    · intro u hu v hv
      have hu' : (b.loopBetti R x n u).OrderGE 1 := by
        rw [orderGE_one, aug_loopBetti]; exact hu
      rw [map_mul, Nat.add_comm]
      exact hu'.mul (ih hv)
    · intro _ _ h1 h2
      rw [map_add]
      exact h1.add h2

def loopCoordHom (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopRing R x n →ₐ[R] TWords R α n :=
  Ideal.Quotient.liftₐ _ (b.loopBetti R x n) fun _ h =>
    (orderGE_succ_iff _).mp (b.orderGE_loopBetti n h)

theorem loopCoordHom_project (u : LoopAlgebra R x) :
    b.loopCoordHom R x n (LoopRing.project n u) = b.loopBetti R x n u := rfl

@[simp] theorem loopCoordHom_of (p : BasedLoop C x) :
    b.loopCoordHom R x n (LoopRing.of R x n p) = b.betti R n p := by
  rw [← LoopRing.project_of, loopCoordHom_project, loopBetti_of]

variable [Finite α]

def loopCoordInv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    TWords R α n →ₐ[R] LoopRing R x n :=
  Series.eval (fun i => LoopRing.of R x n (b.gen x i) - 1) (LoopRing.prod_eq_zero _)

theorem loopCoordInv_X (i : α) :
    b.loopCoordInv R x n (X i) = LoopRing.of R x n (b.gen x i) - 1 := eval_X ..

theorem loopCoordInv_betti (p : BasedLoop C x) :
    b.loopCoordInv R x n (b.betti R n p) = LoopRing.of R x n p := by
  have h : (b.loopCoordInv R x n).toMonoidHom.comp ((b.bettiSeries R n).loopHom x) =
      LoopRing.of R x n := by
    apply b.hom_ext
    intro i
    change b.loopCoordInv R x n (b.betti R n (b.gen x i)) = _
    rw [betti_gen, map_add, map_one, loopCoordInv_X, add_comm, sub_add_cancel]
  exact DFunLike.congr_fun h p

/-- The intrinsic Betti loop ring is the word ring. -/
def loopEquiv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    LoopRing R x n ≃ₐ[R] TWords R α n :=
  AlgEquiv.ofAlgHom (b.loopCoordHom R x n) (b.loopCoordInv R x n)
    (Series.alg_ext fun i => by
      rw [AlgHom.comp_apply, loopCoordInv_X, map_sub, map_one, loopCoordHom_of, betti_gen]
      simp)
    (LoopRing.alg_ext fun p => by
      rw [AlgHom.comp_apply, loopCoordHom_of, loopCoordInv_betti, AlgHom.id_apply])

@[simp] theorem loopEquiv_project (u : LoopAlgebra R x) :
    b.loopEquiv R x n (LoopRing.project n u) = b.loopBetti R x n u :=
  b.loopCoordHom_project u

@[simp] theorem loopEquiv_of (p : BasedLoop C x) :
    b.loopEquiv R x n (LoopRing.of R x n p) = b.betti R n p :=
  b.loopCoordHom_of p

theorem loopBetti_eq_zero (u : LoopAlgebra R x) :
    b.loopBetti R x n u = 0 ↔ u ∈ LoopAlgebra.I R x ^ (n+1) := by
  rw [← loopEquiv_project, EmbeddingLike.map_eq_zero_iff, LoopRing.project_eq_zero]

omit [Finite α] in
theorem trunc_loopBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (u : LoopAlgebra R x) :
    trunc h (b.loopBetti R x n u) = b.loopBetti R x m u :=
  DFunLike.congr_fun (f := (trunc h).comp (b.loopBetti R x n))
    (LoopAlgebra.alg_ext (by simp)) u

theorem orderGE_loopBetti_iff {m : ℕ} (h : m ≤ n+1) (u : LoopAlgebra R x) :
    (b.loopBetti R x n u).OrderGE m ↔ u ∈ LoopAlgebra.I R x ^ m := by
  cases m with
  | zero => simp [Submodule.pow_zero]
  | succ m =>
    have hm : Bound.fin m ≤ .fin n := by simpa using h
    rw [← trunc_eq_zero hm, trunc_loopBetti, loopBetti_eq_zero]

end PathBasis

/-- Linearized homotopy classes. -/
abbrev PathModule (R : Type*) [CommRing R] (x y : C) := πpath x y →₀ R

namespace PathModule

def of (R : Type*) [CommRing R] (p : πpath x y) : PathModule R x y :=
  Finsupp.single p 1

theorem induction {P : PathModule R x y → Prop}
    (zero : P 0) (add : ∀ u v, P u → P v → P (u + v))
    (smul : ∀ (r : R) u, P u → P (r • u))
    (path : ∀ p, P (of R p))
    (u : PathModule R x y) : P u := by
  refine Finsupp.induction_linear u zero add ?_
  intro p r
  simpa [of] using smul r _ (path p)

/-- Composition product. -/
def comp : PathModule R y z →ₗ[R] PathModule R x y →ₗ[R] PathModule R x z :=
  Finsupp.linearCombination R fun q =>
    Finsupp.linearCombination R fun p => of R (p.trans q)

@[simp] theorem comp_of (q : πpath y z) (p : πpath x y) :
    comp (of R q) (of R p) = of R (p.trans q) := by simp [comp, of]

@[simp] theorem refl_comp (u : PathModule R x y) :
    comp (of R (.refl y)) u = u := by
  induction u using PathModule.induction <;> simp [*]

@[simp] theorem comp_refl (u : PathModule R x y) :
    comp u (of R (.refl x)) = u := by
  induction u using PathModule.induction <;> simp [*]

theorem comp_assoc {a : C}
    (u : PathModule R y z) (v : PathModule R x y) (w : PathModule R a x) :
    comp (comp u v) w = comp u (comp v w) := by
  induction w using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction with
    | path _ =>
      induction u using PathModule.induction <;> simp [*]
    | _ => simp [*]
  | _ => simp [*]

/-- For loops, this module is the loop group algebra. -/
def toLoopAlgebra : PathModule R x x ≃ₗ[R] LoopAlgebra R x :=
  (MonoidAlgebra.coeffLinearEquiv R).symm

@[simp] theorem toLoopAlgebra_of (p : πpath x x) :
    toLoopAlgebra (of R p) = LoopAlgebra.of R x p := rfl

@[simp] theorem toLoopAlgebra_comp (u v : PathModule R x x) :
    toLoopAlgebra (comp u v) = toLoopAlgebra u * toLoopAlgebra v := by
  induction u using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction with
    | path _ =>
      rw [comp_of, toLoopAlgebra_of, toLoopAlgebra_of, toLoopAlgebra_of, ← map_mul,
          BasedLoop.mul_def]
    | _ => simp [*, mul_add]
  | _ => simp [*, add_mul]

/-- Right action by a power of the augmentation ideal at x. -/
def right (R : Type*) [CommRing R] (x y : C) (m : ℕ) : Submodule R (PathModule R x y) :=
  Submodule.span R {w | ∃ u v, toLoopAlgebra v ∈ LoopAlgebra.I R x ^ m ∧ comp u v = w}

/-- Left action by a power of the augmentation ideal at y. -/
def left (R : Type*) [CommRing R] (x y : C) (m : ℕ) : Submodule R (PathModule R x y) :=
  Submodule.span R {w | ∃ u v, toLoopAlgebra u ∈ LoopAlgebra.I R y ^ m ∧ comp u v = w}

end PathModule

/-- Intrinsic Betti path quotient. -/
abbrev PathQuotient (R : Type*) [CommRing R] (x y : C) (n : ℕ) :=
  PathModule R x y ⧸ PathModule.right R x y (n+1)

def PathQuotient.project (n : ℕ) : PathModule R x y →ₗ[R] PathQuotient R x y n :=
  Submodule.mkQ _

def PathQuotient.of (R : Type*) [CommRing R] (n : ℕ) (p : πpath x y) : PathQuotient R x y n :=
  project n (PathModule.of R p)

namespace PathBasis
open PathModule hiding of

variable (b : PathBasis C α)

def pathBetti (R : Type*) [CommRing R] (n : ℕ) :
    PathModule R x y →ₗ[R] TWords R α n :=
  Finsupp.linearCombination R (b.betti R n)

@[simp] theorem pathBetti_of (p : πpath x y) :
    b.pathBetti R n (PathModule.of R p) = b.betti R n p := by
  simp [pathBetti, PathModule.of]

@[simp] theorem loopBetti_toLoopAlgebra (u : PathModule R x x) :
    b.loopBetti R x n (toLoopAlgebra u) = b.pathBetti R n u := by
  induction u using PathModule.induction <;> simp [*]

@[simp] theorem pathBetti_comp (u : PathModule R y z) (v : PathModule R x y) :
    b.pathBetti R n (comp u v) = b.pathBetti R n u * b.pathBetti R n v := by
  induction u using PathModule.induction with
  | path _ =>
    induction v using PathModule.induction <;> simp [*, mul_add]
  | _ => simp [*, add_mul]

theorem orderGE_of_right {m : ℕ} {w : PathModule R x y} (h : w ∈ right R x y m) :
    (b.pathBetti R n w).OrderGE m := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨u,v,hv,rfl⟩ := hw
    rw [pathBetti_comp, ← b.loopBetti_toLoopAlgebra v]
    exact (b.orderGE_loopBetti n hv).mul_left _
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ _ i => rw [map_smul]; exact i.smul _

theorem orderGE_of_left {m : ℕ} {w : PathModule R x y} (h : w ∈ left R x y m) :
    (b.pathBetti R n w).OrderGE m := by
  induction h using Submodule.span_induction with
  | mem _ hw =>
    obtain ⟨u,v,hu,rfl⟩ := hw
    rw [pathBetti_comp, ← b.loopBetti_toLoopAlgebra u]
    exact (b.orderGE_loopBetti n hu).mul_right _
  | zero => simp
  | add _ _ _ _ i j => rw [map_add]; exact i.add j
  | smul _ _ _ i => rw [map_smul]; exact i.smul _

def pathCoord (R : Type*) [CommRing R] (n : ℕ) :
    PathQuotient R x y n →ₗ[R] TWords R α n :=
  (right R x y (n+1)).liftQ (b.pathBetti R n) fun _ h =>
    LinearMap.mem_ker.mpr <| (orderGE_succ_iff _).mp <| b.orderGE_of_right h

theorem pathCoord_project (w : PathModule R x y) :
    b.pathCoord R n (PathQuotient.project n w) = b.pathBetti R n w := rfl

variable [Finite α]

theorem orderGE_iff_right {m : ℕ} (hm : m ≤ n+1) (w : PathModule R x y) :
    (b.pathBetti R n w).OrderGE m ↔ w ∈ right R x y m := by
  refine ⟨fun h => ?_, b.orderGE_of_right⟩
  refine Submodule.subset_span ⟨PathModule.of R (b.refPath x y),
    comp (PathModule.of R (b.refPath y x)) w, ?_, ?_⟩
  · rwa [← b.orderGE_loopBetti_iff hm, loopBetti_toLoopAlgebra, pathBetti_comp,
         pathBetti_of, betti_refPath, one_mul]
  · rw [← comp_assoc]; simp

theorem orderGE_iff_left {m : ℕ} (hm : m ≤ n+1) (w : PathModule R x y) :
    (b.pathBetti R n w).OrderGE m ↔ w ∈ left R x y m := by
  refine ⟨fun h => ?_, b.orderGE_of_left⟩
  refine Submodule.subset_span ⟨comp w (PathModule.of R (b.refPath y x)),
    PathModule.of R (b.refPath x y), ?_, ?_⟩
  · rwa [← b.orderGE_loopBetti_iff hm, loopBetti_toLoopAlgebra, pathBetti_comp,
         pathBetti_of, betti_refPath, mul_one]
  · rw [comp_assoc]; simp

include b in
theorem left_eq_right (m : ℕ) : left R x y m = right R x y m :=
  Submodule.ext fun w =>
    (b.orderGE_iff_left (Nat.le_succ m) w).symm.trans (b.orderGE_iff_right (Nat.le_succ m) w)

theorem pathBetti_eq_zero (w : PathModule R x y) :
    b.pathBetti R n w = 0 ↔ w ∈ right R x y (n+1) := by
  rw [← orderGE_succ_iff, b.orderGE_iff_right le_rfl]

theorem pathBetti_surjective :
    Function.Surjective (b.pathBetti R n : PathModule R x y → _) := by
  intro f
  change f ∈ LinearMap.range _
  induction f using b.betti_induction x y with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p => exact ⟨_, b.pathBetti_of p⟩

/-- The intrinsic Betti path module is the word space. -/
def pathEquiv (R : Type*) [CommRing R] (x y : C) (n : ℕ) :
    PathQuotient R x y n ≃ₗ[R] TWords R α n :=
  .ofBijective (b.pathCoord R n) (by
    constructor
    · refine LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ fun w h => ?_)
      exact (b.pathBetti_eq_zero w).mp (LinearMap.mem_ker.mp h)
    · intro f
      obtain ⟨w, rfl⟩ := b.pathBetti_surjective (x := x) (y := y) f
      exact ⟨_, b.pathCoord_project w⟩)

@[simp] theorem pathEquiv_project (w : PathModule R x y) :
    b.pathEquiv R x y n (PathQuotient.project n w) = b.pathBetti R n w :=
  b.pathCoord_project w

@[simp] theorem pathEquiv_of (p : πpath x y) :
    b.pathEquiv R x y n (PathQuotient.of R n p) = b.betti R n p :=
  b.pathBetti_of p

theorem pathEquiv_comp_project (u : PathModule R y z) (v : PathModule R x y) :
    b.pathEquiv R x z n (PathQuotient.project n (comp u v)) =
      b.pathEquiv R y z n (PathQuotient.project n u) *
      b.pathEquiv R x y n (PathQuotient.project n v) := by simp

theorem pathEquiv_right_action (u : PathModule R x y) (g : LoopAlgebra R x) :
    b.pathEquiv R x y n (PathQuotient.project n (comp u (toLoopAlgebra.symm g))) =
      b.pathEquiv R x y n (PathQuotient.project n u) *
      b.loopEquiv R x n (LoopRing.project n g) := by
  rw [pathEquiv_comp_project, pathEquiv_project (w := toLoopAlgebra.symm g),
      ← loopBetti_toLoopAlgebra, LinearEquiv.apply_symm_apply, loopEquiv_project]

/-- For loops, the intrinsic path quotient as a module is the
intrinsic loop ring. -/
def pathLoopEquiv (R : Type*) [CommRing R] (x : C) (n : ℕ) :
    PathQuotient R x x n ≃ₗ[R] LoopRing R x n :=
  (b.pathEquiv R x x n).trans (b.loopEquiv R x n).symm.toLinearEquiv

theorem pathLoopEquiv_project (w : PathModule R x x) :
    b.pathLoopEquiv R x n (PathQuotient.project n w) =
      LoopRing.project n (toLoopAlgebra w) := by
  apply (b.loopEquiv R x n).injective
  rw [loopEquiv_project, loopBetti_toLoopAlgebra, ← pathEquiv_project]
  exact AlgEquiv.apply_symm_apply ..

variable {β : Type*} [Finite β]

theorem changeBasis_pathEquiv (b' : PathBasis C β) (w : PathQuotient R x y n) :
    b.changeBasis R n b' x y (b.pathEquiv R x y n w) = b'.pathEquiv R x y n w := by
  obtain ⟨u,hu⟩ := Submodule.mkQ_surjective _ w
  change PathQuotient.project n u = w at hu
  subst w
  rw [pathEquiv_project, pathEquiv_project]
  induction u using PathModule.induction <;> simp [*]

theorem changeBasis_loopEquiv (b' : PathBasis C β) (u : LoopRing R x n) :
    b.changeBasis R n b' x x (b.loopEquiv R x n u) = b'.loopEquiv R x n u := by
  obtain ⟨u, rfl⟩ := LoopRing.project_surjective _ u
  obtain ⟨w, rfl⟩ := toLoopAlgebra.surjective u
  simpa using b.changeBasis_pathEquiv b' (PathQuotient.project n w)

end PathBasis

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Spec
section

/-!
# Loop comparison generation: statements

The ordinary part of prop:loop-field. The integration in the specification
of the comparison is directly the same nested integral as in the curve-period
definition, `wordIntegral`. We give generation both over qbar and over number
fields. Input affine curve via its coordinate ring.

The tangential and general connection results are addressed separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

open Curves KaehlerDifferential TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {σ : k →+* ℂ}
variable {α : Type}

/-- Algebra isomorphism space. Parameter `n = j-1` (include length n). -/
abbrev Comparisons (x : Sol σ A) (α : Type) (n : ℕ) :=
  (ℂ ⊗[ℚ] LoopRing ℚ x n) ≃ₐ[ℂ] TWords ℂ α n

/-- On piecewise smooth loop classes, computed by nested integrals.
The letterforms may have arbitrary presentations `W`. -/
def Correct {x : Sol σ A} {n : ℕ} (ω : α → Ω[A⁄k])
    (C : Comparisons x α n) : Prop :=
  ∀ (W : α → List (A × A)), (∀ i, omegaExpr k (W i) = ω i) →
  ∀ (p : Path x x) (γ : ℝ → Sol σ A), PiecewiseSmooth γ →
    (∀ t : unitInterval, p t = γ t) → ∀ w : Word α n,
    (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n (Path.Homotopic.Quotient.mk p))).coeff w =
      wordIntegral (pullCoeff γ) (w.val.map W) 1

/-- Matrix in rational Betti and complex word-algebra bases. -/
def coefficients {x : Sol σ A} {n : ℕ} (C : Comparisons x α n)
    {ι κ : Type}
    (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) : Matrix ι κ ℂ :=
  Matrix.of fun i j => d.repr (C (1 ⊗ₜ[ℚ] b j)) i

def OverQbar {ι : Type} {n : ℕ}
    (d : Module.Basis ι ℂ (TWords ℂ α n)) : Prop :=
  ∀ i w, (d i).coeff w ∈ qbar

/-- Input of regular forms presenting a basis for first de Rham cohomology. -/
def Ready (ω : α → Ω[A⁄k]) : Prop :=
  ∃ b : Module.Basis α k (HdR k A), ∀ i, b i = classOf k A (ω i)

/-- Entries contained, for *some* choice of such presentation
and of Betti and algebraic de Rham bases. -/
def Captured (x : Sol σ A) (n : ℕ) (F : IntermediateField qbar ℂ) : Prop :=
  ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω ∧
  ∃ C : Comparisons x α n, Correct ω C ∧
  ∃ (ι κ : Type) (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)),
    OverQbar d ∧ ∀ i j, coefficients C b d i j ∈ F

/-- The ordinary field result. -/
structure LoopField : Prop where
  ready (k A : Type) [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) (σ : k →+* ℂ) :
    Module.Finite k (HdR k A) ∧ ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω
  comparison {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {α : Type} (ω : α → Ω[A⁄k]) (hw : Ready ω)
    {σ : k →+* ℂ} (x : Sol σ A) (n : ℕ) :
    Finite α ∧ Module.Finite ℚ (LoopRing ℚ x n) ∧
    ∃! C : Comparisons x α n, Correct ω C
  upper {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {α : Type} (ω : α → Ω[A⁄k]) (hw : Ready ω)
    {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ qbar)
    (n : ℕ) (C : Comparisons x α n) (hc : Correct ω C)
    {ι κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) (hd : OverQbar d) :
    ∀ i j, coefficients C b d i j ∈ periodField
  captured {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ qbar) (n : ℕ) :
    Captured x n periodField
  numbers {k A : Type} [Field k] [NumberField k] [CommRing A] [Algebra k A]
    {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ Set.range σ) :
    ∀ f, x f ∈ qbar
  strict_curves (F : IntermediateField qbar ℂ) :
    (∀ (A : Type) [CommRing A] [Algebra qbar A] [SmoothCurve qbar A],
      GeoConn qbar A → ∀ c : ℝ → Sol (algebraMap qbar ℂ) A,
      (∀ f, ContDiff ℝ (WithTop.some ⊤) (fun s => c s f)) → PiecewiseSmooth c →
      (∀ f, c 0 f ∈ qbar) → (∀ f, c 1 f ∈ qbar) →
      ∀ w, wordIntegral (pullCoeff c) w 1 ∈ F) →
    periodField ≤ F
  lower (F : IntermediateField qbar ℂ) :
    (∀ (L : Line qbar), 2 ≤ (L.poles (algebraMap qbar ℂ)).card →
      ∀ (B : Cover L), GeoConn qbar B →
      ∀ x : Sol (algebraMap qbar ℂ) B, (∀ f, x f ∈ qbar) →
      ∀ n, Captured x n F) →
    periodField ≤ F
  lower_numbers (F : IntermediateField qbar ℂ) :
    (∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ)
      (L : Line k), 2 ≤ (L.poles σ).card →
      ∀ (B : Cover L), GeoConn k B →
      ∀ x : Sol σ B, (∀ f, x f ∈ Set.range σ) →
      ∀ n, Captured x n F) →
    periodField ≤ F

end OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Compare
section

/-!
# Intrinsic loop comparison

Put together the developments in `Curves` to construct and identify the
comparison of the coefficient-field specification.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

open Curves KaehlerDifferential TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {σ : k →+* ℂ}
variable {α : Type}

section Betti

variable {X : Type} [TopologicalSpace X] [Finite α]
variable (b : PathBasis X α) (x : X) (n : ℕ)

include b in
theorem betti_exists :
    ∃ e : (ℂ ⊗[ℚ] LoopRing ℚ x n) ≃ₐ[ℂ] TWords ℂ α n,
      ∀ p : BasedLoop X x,
        e (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) = b.betti ℂ n p := by
  let i := b.loopEquiv ℚ x n
  let φ : TWords ℚ α n →ₐ[ℚ] TWords ℂ α n :=
    (Series.map (algebraMap ℚ ℂ)).toRatAlgHom
  let f := Algebra.TensorProduct.lift (Algebra.ofId ℂ (TWords ℂ α n)) (φ.comp i.toAlgHom)
    (fun z _ => Algebra.commutes z _)
  have f_loop (p : BasedLoop X x) :
      f (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) = b.betti ℂ n p := by
    calc
      f (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) =
          (Algebra.ofId ℂ (TWords ℂ α n)) 1 * (φ.comp i.toAlgHom) (LoopRing.of ℚ x n p) :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      _ = φ (b.betti ℚ n p) := by
        simp only [map_one, one_mul, AlgHom.comp_apply]
        exact congrArg φ (b.loopEquiv_of p)
      _ = _ := b.map_betti (algebraMap ℚ ℂ) p
  have surge : Function.Surjective f.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_betti x x, Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p, f_loop p⟩
  let _ := Fintype.ofFinite (Word α n)
  have : Module.Finite ℚ (LoopRing ℚ x n) := Module.Finite.equiv i.symm.toLinearEquiv
  have inj : Function.Injective f.toLinearMap := by
    rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [Module.finrank_baseChange, i.toLinearEquiv.finrank_eq,
      Module.finrank_eq_card_basis (Series.basis ℚ α n),
      Module.finrank_eq_card_basis (Series.basis ℂ α n)]
  exact ⟨AlgEquiv.ofBijective f ⟨inj,surge⟩, f_loop⟩

end Betti

theorem Ready.iff {ω : α → Ω[A⁄k]} : Ready ω ↔ IsFormBasis ω :=
  ⟨fun ⟨b,h⟩ => .of_basis b h, fun h => ⟨h.basis,h.basis_apply⟩⟩

section Comparison

variable [SmoothCurve k A] {ω : α → Ω[A⁄k]} {x : Sol σ A} {n : ℕ}

theorem correct_iff [IteratedComparison] (C : Comparisons x α n) :
    Correct ω C ↔ ∀ (p : BasedLoop _ x) (w : Word α n),
      (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p)).coeff w = regularWord p (w.val.map ω) := by
  constructor
  · intro h p w
    choose W hW using fun i => exists_omegaExpr (ω i)
    change πpath x x at p
    obtain ⟨p,rfl,-,hp⟩ := IteratedComparison.smooth p
    rw [h W hW p _ hp (by simp), ← IteratedComparison.word p hp (by simp),
      List.map_map, show omegaExpr k ∘ W = ω from funext hW]
  · intro h W hW p _ hp hh w
    rw [h, ← IteratedComparison.word p hp hh, List.map_map,
      show omegaExpr k ∘ W = ω from funext hW]

theorem Correct.unique [IteratedComparison] {C D : Comparisons x α n}
    (hc : Correct ω C) (hd : Correct ω D) : C = D := by
  suffices h : C.toAlgHom = D.toAlgHom from by
    apply AlgEquiv.ext
    have := DFunLike.congr_fun h
    exact this
  refine Algebra.TensorProduct.ext (by ext) (LoopRing.alg_ext fun p => ?_)
  apply Series.coeff_injective
  exact funext fun w => ((correct_iff _).mp hc p w).trans
    ((correct_iff _).mp hd p w).symm

variable [FreeCurve] [Curves.Perfect] [CurveConn]

theorem finite_hdR (h : GeoConn k A) (σ : k →+* ℂ) : Module.Finite k (HdR k A) := by
  have := h.connected σ
  exact PathBasis.finite_hdR σ

theorem Ready.finite (h : GeoConn k A) (σ : k →+* ℂ) (hw : Ready ω) : Finite α := by
  have := finite_hdR h σ
  exact Module.Finite.finite_basis (Ready.iff.mp hw).basis

variable [CurveTopo] [IteratedComparison]

theorem comparison (h : GeoConn k A) (hw : Ready ω) (x : Sol σ A) (n : ℕ) :
    Finite α ∧ Module.Finite ℚ (LoopRing ℚ x n) ∧
    ∃! C : Comparisons x α n, Correct ω C := by
  have := h.connected σ
  have := hw.finite h σ
  rw [Ready.iff] at hw
  obtain ⟨b⟩ := hw.pathBasis σ
  refine ⟨this, Module.Finite.equiv (b.loopEquiv ℚ x n).symm.toLinearEquiv, ?_⟩
  obtain ⟨e, he⟩ := betti_exists b x n
  have : IsAnalyticCurve (Sol σ A) := analyticCurve
  let l := LinearEquiv.ofBijective _ (b.bijective_comparison hw n x x)
  let E := AlgEquiv.ofLinearEquiv l (by change b.lift _ _ _ 1 = 1; simp)
    (fun f g => b.lift_mul _ _ _ _ f g)
  refine existsUnique_of_exists_of_unique ⟨e.trans E,(correct_iff _).mpr ?_⟩
    (fun _ _ => Correct.unique)
  intro p w
  rw [AlgEquiv.trans_apply, he]
  change (b.comparison _ _ _ _ _).coeff _ = _
  rw [b.comparison_betti]
  exact regularHolonomy_coeff ω n p w

end Comparison

section Membership

variable {ι : Type} {n : ℕ} [Finite α] {d : Module.Basis ι ℂ (TWords ℂ α n)}

theorem OverQbar.mem_iff (hd : OverQbar d) (F : IntermediateField qbar ℂ)
    (u : TWords ℂ α n) :
    (∀ i, d.repr u i ∈ F) ↔ ∀ w, u.coeff w ∈ F := by
  have mem (z : ℂ) : z ∈ Set.range (algebraMap F ℂ) ↔ z ∈ F :=
    ⟨by rintro ⟨⟨_,h⟩,rfl⟩; exact h, fun h => ⟨⟨z,h⟩,rfl⟩⟩
  let s := Series.basis ℂ α n
  have := Module.Finite.finite_basis d
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Word α n)
  haveI : Module.IsTorsionFree F ℂ := by
    refine Module.IsTorsionFree.of_smul_eq_zero (fun r m h => ?_)
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun e => (algebraMap F ℂ).injective (e.trans (map_zero _).symm)) id
  have hs (_u) : _u ∈ Submodule.span F (Set.range s) ↔ ∀ w, _u.coeff w ∈ F := by
    simp only [s, Module.Basis.mem_span_iff_repr_mem, Series.basis_repr, mem, Series.coeff_eq]
  have eq : Submodule.span F (Set.range d) = Submodule.span F (Set.range s) := by
    have := Module.Finite.of_basis (s.restrictScalars F)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact (hs _).mpr fun w => F.algebraMap_mem ⟨_,hd i w⟩
    · rw [Module.finrank_eq_card_basis (d.restrictScalars F),
        Module.finrank_eq_card_basis (s.restrictScalars F)]
      exact Fintype.card_congr (d.indexEquiv s)
  rw [← hs, ← eq, d.mem_span_iff_repr_mem F]; simp only [mem]

lemma span_loops {X : Type} [TopologicalSpace X] (x : X) :
    Submodule.span ℚ (Set.range (LoopRing.of ℚ x n)) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  obtain ⟨g,rfl⟩ := LoopRing.project_surjective n u
  induction g using MonoidAlgebra.induction_on with
  | of m => exact Submodule.subset_span ⟨m,rfl⟩
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma spanned_all {X : Type} [AddCommGroup X] [Module ℚ X] {I : Type} (v : I → X)
    (h : Submodule.span ℚ (Set.range v) = ⊤)
    (f : X →ₗ[ℚ] ℂ) (F : IntermediateField qbar ℂ) :
    (∀ i, f (v i) ∈ F) ↔ (∀ x, f x ∈ F) := by
  refine ⟨fun H x => ?_, fun H i => H _⟩
  have hx : x ∈ Submodule.span ℚ (Set.range v) := by simp [h]
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact H i
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul _ _ _ hu => rw [map_smul, Rat.smul_def]; exact F.mul_mem ((F.restrictScalars ℚ).algebraMap_mem _) hu

variable [SmoothCurve k A] [IteratedComparison] {ω : α → Ω[A⁄k]} {x : Sol σ A}

/-- Entries in F iff the comparison takes values in F on loop inputs,
in standard word coordinates. -/
theorem Correct.mem_iff {C : Comparisons x α n} (hc : Correct ω C)
    {κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n)) (hd : OverQbar d)
    (F : IntermediateField qbar ℂ) :
    (∀ i j, coefficients C b d i j ∈ F) ↔
      ∀ (p : BasedLoop _ x) (w : Word α n),
        regularWord p (w.val.map ω) ∈ F := by
  let g (i) : LoopRing ℚ x n →ₗ[ℚ] ℂ :=
    (((d.coord i).comp C.toLinearMap).restrictScalars ℚ).comp (mk ℚ _ _ 1)
  have step (i) : (∀ j, coefficients C b d i j ∈ F) ↔
      ∀ p, g i (LoopRing.of ℚ x n p) ∈ F :=
    (spanned_all b b.span_eq (g i) F).trans (spanned_all _ (span_loops x) _ _).symm
  simp_rw [step, ← (correct_iff _).mp hc]
  rw [forall_comm]
  exact forall_congr' (fun p => hd.mem_iff F (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p)))

omit [IteratedComparison] in
theorem overQbar_basis : OverQbar (Series.basis ℂ α n) := by
  classical
  intro i w
  rw [Series.coeff_eq, ← Series.basis_repr, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

end Membership

theorem ready_exists (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω := by
  obtain ⟨ω,h⟩ := IsFormBasis.exists_of_basis (Module.Free.chooseBasis k (HdR k A))
  exact ⟨_,ω,Ready.iff.mpr h⟩

variable [FreeCurve] [Curves.Perfect] [CurveConn] [IteratedComparison] [SmoothCurve k A]

theorem Captured.words {F : IntermediateField qbar ℂ} {x : Sol σ A} {n : ℕ}
    (h : GeoConn k A) (hc : Captured x n F) :
    ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[A⁄k]),
        Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F := by
  obtain ⟨α,ω,hω,C,hc,_,_,b,d,hd,hF⟩ := hc
  have := hω.finite h σ
  exact ⟨_, Fintype.ofFinite α, ω, (Ready.iff.mp hω).span,
    fun p w hw => (hc.mem_iff b hd F).mp hF p ⟨w,hw⟩⟩

variable [OrdinaryLoopField]

theorem Correct.upper {x : Sol σ A} (h : GeoConn k A) (hx : ∀ f, x f ∈ qbar)
    {ω : α → Ω[A⁄k]} (hw : Ready ω)
    {n : ℕ} {C : Comparisons x α n} (hc : Correct ω C)
    {ι κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) (hd : OverQbar d) :
    ∀ i j, coefficients C b d i j ∈ periodField := by
  have := hw.finite h σ
  rw [hc.mem_iff b hd]
  exact fun p _ => OrdinaryLoopField.upper p _ hx hx

/-- Number-field counterpart to the lower inclusion input in
`OrdinaryLoopField`. -/
def NFLoopField : Prop :=
  ∀ F : IntermediateField qbar ℂ,
    (∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ)
      (L : Line k), 2 ≤ (L.poles σ).card →
      ∀ (B : Cover L), GeoConn k B →
      ∀ x : Sol σ B, (∀ f, x f ∈ Set.range σ) →
      ∀ n : ℕ, ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[B⁄k]),
        Submodule.span k (Set.range (fun i => classOf k B (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F) →
    periodField ≤ F

theorem LoopField.assemblyStep [CurveTopo] (hNF : NFLoopField) :
    LoopField where
  ready k A _ _ _ _ h σ := ⟨finite_hdR h σ, ready_exists k A⟩
  comparison h _ _ hw := Coefficient.comparison h hw
  upper h _ _ hw _ _ hx _ _ hc := hc.upper h hx hw
  captured {k A} _ _ _ _ h {σ} x hx n := by
    obtain ⟨α,ω,hw⟩ := ready_exists k A
    obtain ⟨_,_,C,hc,-⟩ := Coefficient.comparison h hw x n
    exact ⟨α,ω,hw,C,hc,_,_,Module.Free.chooseBasis _ _,Series.basis ℂ α n,overQbar_basis,
      hc.upper h hx hw _ _ overQbar_basis⟩
  numbers {k A} _ _ _ _ {σ} x hx f := by
    obtain ⟨r,e⟩ := hx f
    rw [← e]
    exact (Algebra.IsIntegral.isIntegral r).map σ.toRatAlgHom
  strict_curves F h := by
    apply OrdinaryLoopField.lower
    intro L c B g x a n
    obtain ⟨α,ω,hw⟩ := ready_exists qbar B
    have := hw.finite g (algebraMap qbar ℂ)
    refine ⟨α,Fintype.ofFinite α,ω,(Ready.iff.mp hw).span, ?_⟩
    intro γ w _
    obtain ⟨p,rfl,hp,hc⟩ := IteratedComparison.smooth γ
    choose W hW using fun i => exists_omegaExpr (ω i)
    have e := IteratedComparison.word p hc (by simp) (w.map W)
    rw [List.map_map, show omegaExpr qbar ∘ W = ω from funext hW] at e
    rw [e]
    apply h B g _ _ hc (by simpa using a) (by simpa using a)
    intro f
    exact contDiff_iff_contDiffAt.mpr fun s =>
      ((Sol.regAt_apply _ f).comp (hp s)).contDiffAt
  lower F h := OrdinaryLoopField.lower F
    (fun L c B g x a n => (h L c B g x a n).words g)
  lower_numbers F h := hNF F
    (fun k _ _ σ L c B g x a n => (h k σ L c B g x a n).words g)

end OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

end
end
end
