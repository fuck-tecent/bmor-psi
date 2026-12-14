import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Basic
section

/-!
# Circuits: form for monoidal spaces and operations

Infrastructure for the Schanuel proof. Registers carry sets of states.
We can combine registers, combine states on registers in parallel, and run
reversible gates on registers. See `GateSystem` (registers) and `Wires` (states).
Tensor-symmetry laws for gates will be separate from the form.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

universe u v

/-- Registers `A : R` and gates `A ⇝ B`. Merely the signature. -/
class GateSystem (R : Type u) where
  pair : R → R → R
  Gate : R → R → Type
  idG {A} : Gate A A
  invG {A B} : Gate A B → Gate B A
  seq {A B C} : Gate A B → Gate B C → Gate A C
  par {A B C D} : Gate A C → Gate B D → Gate (pair A B) (pair C D)
  swapG {A B} : Gate (pair A B) (pair B A)
  assocG {A B C} : Gate (pair (pair A B) C) (pair A (pair B C))
  unitR : R
  leftG {A} : Gate (pair unitR A) A
  rightG {A} : Gate (pair A unitR) A

export GateSystem (pair Gate idG invG swapG assocG unitR leftG rightG)

variable {R : Type u} [GateSystem R]

class Wiring (X : R → Type v) where
  run {A B} (g : (GateSystem.Gate A B)) : X A → X B
  pack {A B} : X A → X B → X ((GateSystem.pair A B))
  vac : X unitR

export Wiring (run pack vac)

/-- Laws on pure products of states and the sequential action of gates.
Operations are part of the structure. -/
class Wires (X : R → Type v) extends Wiring X where
  run_id {A} (x : X A) : run idG x = x
  run_inv {A B} (g : (GateSystem.Gate A B)) (x : X A) : run (invG g) (run g x) = x
  run_inv' {A B} (g : (GateSystem.Gate A B)) (x : X B) : run g (run (invG g) x) = x
  run_seq {A B C} (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate B C)) (x : X A) : run ((GateSystem.seq g h)) x = run h (run g x)
  run_par {A B C D} (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B D)) (x : X A) (y : X B) :
    run ((GateSystem.par g h)) ((Wiring.pack x y)) = (Wiring.pack (run g x) (run h y))
  run_swap {A B} (x : X A) (y : X B) : run swapG ((Wiring.pack x y)) = (Wiring.pack y x)
  run_assoc {A B C} (x : X A) (y : X B) (z : X C) :
    run assocG ((Wiring.pack (((Wiring.pack x y))) z)) = (Wiring.pack x (Wiring.pack y z))
  run_left {A} (x : X A) : run leftG ((Wiring.pack vac x)) = x
  run_right {A} (x : X A) : run rightG ((Wiring.pack x vac)) = x

export Wires (run_id run_inv run_inv' run_seq run_par run_swap run_assoc run_left run_right)
@[simp] alias projsch1912p11 := run_id
@[simp] alias projsch1912p12 := run_inv
@[simp] alias projsch1912p13 := run_inv'
@[simp] alias projsch1912p14 := run_par
@[simp] alias projsch1912p15 := run_swap
@[simp] alias projsch1912p16 := run_assoc
@[simp] alias projsch1912p17 := run_left
@[simp] alias projsch1912p18 := run_right

section
variable {X : R → Type v} [Wires X] {A B C D : R}

theorem run_injective (g : (GateSystem.Gate A B)) : Function.Injective (run g : X A → X B) :=
  Function.LeftInverse.injective (run_inv g)

@[simp]
theorem run_inv_swap (x : X A) (y : X B) : run (invG swapG) ((Wiring.pack x y)) = (Wiring.pack y x) := by
  apply run_injective swapG
  simp

@[simp]
theorem run_inv_assoc (x : X A) (y : X B) (z : X C) :
    run (invG assocG) ((Wiring.pack x (Wiring.pack y z))) = (Wiring.pack (((Wiring.pack x y))) z) := by
  apply run_injective assocG
  simp

@[simp]
theorem run_inv_par (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B D)) (x : X C) (y : X D) :
    run (invG ((GateSystem.par g h))) ((Wiring.pack x y)) = (Wiring.pack (run (invG g) x) (run (invG h) y)) := by
  apply run_injective ((GateSystem.par g h))
  simp

@[simp]
theorem run_inv_left (x : X A) : run (invG leftG) x = ((Wiring.pack vac x)) :=
  run_injective leftG (by simp)

@[simp]
theorem run_inv_right (x : X A) : run (invG rightG) x = ((Wiring.pack x vac)) :=
  run_injective rightG (by simp)

end

/-!
# Circuit coherence via token semantics

A balance between two approaches to coherence:

* normalizing wiring diagrams generically in any computable symmetric
  monoidal category (nontrivial to make robust, performant and user
  friendly);
* just run the circuit on input wires, which is often slick for
  rearrangements, but doesn't automatically handle gates whose output wires
  are entangled (a state on a product needn't be a product).

We use token semantics: test on pure products, and split any entangled
intermediate token into pure products **within contexts**. This suffices to
prove coherence by simple symbolic execution. Examples: tests are labels or
vectors, contexts arbitrary functions resp. linear maps.

This file: the semantics (`Token` and `Coherent`),
lemmas to prove coherence and generic gate lemmas. A separate module has
the tactic.
-/

section
/-- Test semantics: a family of context maps for which testing on products suffices. -/
structure Token (X : R → Type v) [Wires X] where
  ctx {A B} : (X A → X B) → Prop
  self (A) : ctx (fun x : X A => x)
  run_ctx {A B C} (g : (GateSystem.Gate B C)) {f : X A → X B} :
    ctx f → ctx (fun a => run g (f a))
  pack_left {A B C} {f : X A → X B} (y : X C) :
    ctx f → ctx (fun a => (Wiring.pack (f a) y))
  pack_right {A B C} {f : X A → X B} (y : X C) :
    ctx f → ctx (fun a => (Wiring.pack y (f a)))
  by_pair {A B C} {f g : X ((GateSystem.pair A B)) → X C} :
    ctx f → ctx g → (∀ a b, f ((Wiring.pack a b)) = g ((Wiring.pack a b))) → ∀ x, f x = g x
  by_vac {A} {f g : X unitR → X A} :
    ctx f → ctx g → f vac = g vac → ∀ x, f x = g x

class Coherent (R : Type u) [GateSystem R] : Prop where
  ext {A B : R} {g h : (GateSystem.Gate A B)} :
    (∀ X : R → Type, ∀ [Wires X], Token X → ∀ x : X A, run g x = run h x) → g = h

variable {X : R → Type v} [Wires X] {A B C D : R}

/-- Token for plain types with products (modulo bijections). -/
def Token.bySurjective
    (he : ∀ A B, ∀ z : X ((GateSystem.pair A B)), ∃ x y, (Wiring.pack x y) = z)
    (he0 : ∀ z : X unitR, z = vac) :
    Token X where
  ctx _ := True
  self _ := ⟨⟩
  run_ctx _ _ _ := ⟨⟩
  pack_left _ _ := ⟨⟩
  pack_right _ _ := ⟨⟩
  by_pair _ _ h x := by obtain ⟨a,b,rfl⟩ := he _ _ x; exact h a b
  by_vac _ _ h x := by rw [he0 x]; exact h

theorem Token.run_only (t : Token X) (g : (GateSystem.Gate A B)) : t.ctx (run g) :=
  t.run_ctx g (t.self A)

/-! ## Gate algebra -/

variable {E F G : R} [Coherent R]

@[simp]
theorem id_seq (g : (GateSystem.Gate A B)) : (GateSystem.seq idG g) = g :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_id]

@[simp]
theorem seq_id (g : (GateSystem.Gate A B)) : (GateSystem.seq g idG) = g :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_id]

theorem seq_assoc (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate B C)) (k : (GateSystem.Gate C D)) :
    (GateSystem.seq (((GateSystem.seq g h))) k) = (GateSystem.seq g (GateSystem.seq h k)) :=
  Coherent.ext fun _ _ _ _ => by simp only [run_seq]

@[simp]
theorem inv_seq_self (g : (GateSystem.Gate A B)) : (GateSystem.seq (invG g) g) = idG :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_inv', run_id]

@[simp]
theorem self_seq_inv (g : (GateSystem.Gate A B)) : (GateSystem.seq g (invG g)) = idG :=
  Coherent.ext fun _ _ _ _ => by rw [run_seq, run_inv, run_id]

@[simp]
theorem inv_seq_self_cancel (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate B C)) :
    (GateSystem.seq (invG g) (GateSystem.seq g h)) = h := by rw [← seq_assoc, inv_seq_self, id_seq]

@[simp]
theorem self_seq_inv_cancel (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate A C)) :
    (GateSystem.seq g (GateSystem.seq (invG g) h)) = h := by rw [← seq_assoc, self_seq_inv, id_seq]

theorem cancel_seq_left (g : (GateSystem.Gate A B)) {h k : (GateSystem.Gate B C)} (e : (GateSystem.seq g h) = (GateSystem.seq g k)) : h = k := by
  rw [← inv_seq_self_cancel g h, e, inv_seq_self_cancel]

theorem cancel_seq_right (g : (GateSystem.Gate B C)) {h k : (GateSystem.Gate A B)} (e : (GateSystem.seq h g) = (GateSystem.seq k g)) : h = k := by
  rw [← seq_id h, ← self_seq_inv g, ← seq_assoc, e, seq_assoc, self_seq_inv, seq_id]

@[simp]
theorem invG_id : invG (idG : (GateSystem.Gate A A)) = idG := by
  rw [← seq_id (invG _), inv_seq_self]

@[simp]
theorem invG_invG (g : (GateSystem.Gate A B)) : invG (invG g) = g := by
  apply cancel_seq_left (invG g)
  rw [self_seq_inv, inv_seq_self]

theorem invG_seq (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate B C)) :
    invG ((GateSystem.seq g h)) = (GateSystem.seq (invG h) (invG g)) := by
  apply cancel_seq_left ((GateSystem.seq g h))
  rw [self_seq_inv, seq_assoc, self_seq_inv_cancel, self_seq_inv]

@[simp]
theorem par_id_id : (GateSystem.par idG idG) = (idG : (GateSystem.Gate (GateSystem.pair A B) (GateSystem.pair A B))) :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by simp

theorem par_seq_par (g : (GateSystem.Gate A B)) (g' : (GateSystem.Gate D E)) (h : (GateSystem.Gate B C)) (h' : (GateSystem.Gate E F)) :
    (GateSystem.seq (GateSystem.par g g') (GateSystem.par h h')) = (GateSystem.par (((GateSystem.seq g h))) (((GateSystem.seq g' h')))) :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by simp only [run_seq, run_par]

theorem invG_par (g : (GateSystem.Gate A B)) (h : (GateSystem.Gate C D)) :
    invG ((GateSystem.par g h)) = (GateSystem.par (invG g) (invG h)) := by
  apply cancel_seq_left ((GateSystem.par g h))
  rw [self_seq_inv, par_seq_par, self_seq_inv, self_seq_inv, par_id_id]

@[simp]
theorem invG_swap : invG (swapG : (GateSystem.Gate (GateSystem.pair A B) (GateSystem.pair B A))) = swapG :=
  Coherent.ext fun _ _ t =>
    t.by_pair (t.run_only _) (t.run_only _) fun _ _ => by rw [run_inv_swap, run_swap]

@[simp]
theorem swap_seq_swap : ((GateSystem.seq swapG swapG) : (GateSystem.Gate (GateSystem.pair A B) (GateSystem.pair A B))) = idG := by
  rw [← invG_swap (A:=A) (B:=B), self_seq_inv]

end

/-! ## Two worlds -/

instance : GateSystem Type where
  pair := Prod
  Gate := Equiv
  idG := Equiv.refl _
  invG := Equiv.symm
  seq := Equiv.trans
  par := Equiv.prodCongr
  swapG := Equiv.prodComm _ _
  assocG := Equiv.prodAssoc _ _ _
  unitR := Unit
  leftG := Equiv.punitProd _
  rightG := Equiv.prodPUnit _

instance : Coherent Type where
  ext H := by
    let X : Type → Type := id
    let : Wires X := {
      run := Equiv.toFun
      pack := Prod.mk
      vac := ()
      run_id := by intros; rfl
      run_inv := fun g => Equiv.left_inv g
      run_inv' := fun g => Equiv.right_inv g
      run_seq := by intros; rfl
      run_par := by intros; rfl
      run_swap := by intros; rfl
      run_assoc := by intros; rfl
      run_left := by intros; rfl
      run_right := by intros; rfl
    }
    exact Equiv.ext (H X (.bySurjective (fun _ _ z => ⟨z.1,z.2,rfl⟩) fun _ => rfl))

variable {I : Type}

instance : GateSystem (I → R) where
  pair A B i := (GateSystem.pair (A i) (B i))
  Gate A B := ∀ i, (GateSystem.Gate (A i) (B i))
  idG _ := idG
  invG g i := invG (g i)
  seq g h i := (GateSystem.seq (g i) (h i))
  par g h i := (GateSystem.par (g i) (h i))
  swapG _ := swapG
  assocG _ := assocG
  unitR _ := unitR
  leftG _ := leftG
  rightG _ := rightG

instance [Coherent R] : Coherent (I → R) where
  ext H := by
    funext i
    apply Coherent.ext
    intro X _ t
    let XI (A : I → R) := X (A i)
    let : Wires XI := {
      run := fun g => run (X:=X) (g i)
      pack := pack (X:=X)
      vac := vac (X:=X)
      run_id := run_id (X:=X)
      run_inv := fun g => run_inv (X:=X) (g i)
      run_inv' := fun g => run_inv' (X:=X) (g i)
      run_seq := fun g h => run_seq (X:=X) (g i) (h i)
      run_par := fun g h => run_par (X:=X) (g i) (h i)
      run_swap := run_swap (X:=X)
      run_assoc := run_assoc (X:=X)
      run_left := run_left (X:=X)
      run_right := run_right (X:=X)
    }
    exact H XI {
      ctx := t.ctx
      self := fun A => t.self (A i)
      run_ctx := fun g => t.run_ctx (g i)
      pack_left := t.pack_left
      pack_right := t.pack_right
      by_pair := t.by_pair
      by_vac := t.by_vac
    }

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Register
section

/-!
# Presentation/register index types

`Frame ι` is the type of coordinate frames varying with the large parameter.
`Reg ι` is the non-degenerate case. `Mats Y X` is short for
`(i : ι) → Matrix (Y i) (X i) ℂ`. Matrix rows always index the output,
columns the input.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- Coordinate frame depending on a parameter. -/
structure Frame (ι : Type) where
  idx : ι → Type
  [fintype : ∀ i, Fintype (idx i)]
  [decidableEq : ∀ i, DecidableEq (idx i)]

instance fieldsch1922p0 : OAI.schProjectionType (@Frame.fintype) := @Frame.fintype
instance fieldsch1922p1 : OAI.schProjectionType (@Frame.decidableEq) := @Frame.decidableEq

variable {ι : Type}

instance : CoeFun (Frame ι) (fun _ => ι → Type) := ⟨Frame.idx⟩

/-- Register: a nondegenerate coordinate frame. -/
structure Reg (ι : Type) extends Frame ι where
  [nonempty : ∀ i, Nonempty (idx i)]

instance fieldsch1922p2 : OAI.schProjectionType (@Reg.nonempty) := @Reg.nonempty

instance : Coe (Reg ι) (Frame ι) := ⟨Reg.toFrame⟩
instance : CoeFun (Reg ι) (fun _ => ι → Type) := ⟨fun X => X.idx⟩

abbrev Mats (Y X : Frame ι) := ∀ i, Matrix (Y i) (X i) ℂ

namespace Frame

/-- Product of frames. Reducible so instance synthesis on the coordinate
product agrees directly. -/
abbrev prod (X Y : Frame ι) : Frame ι := .mk fun i => X i × Y i

abbrev sum (X Y : Frame ι) : Frame ι := .mk fun i => X i ⊕ Y i

abbrev sigma (J : Frame ι)
    (X : ∀ i, J i → Type) [∀ i j, Fintype (X i j)]
    [∀ i j, DecidableEq (X i j)] : Frame ι :=
  .mk fun i => Sigma (X i)

abbrev const (ι X : Type) [Fintype X] [DecidableEq X] : Frame ι := .mk fun _ => X

def dim (X : Frame ι) (i : ι) : ℝ := Fintype.card (X i)

@[simp] lemma dim_prod (X Y : Frame ι) (i : ι) :
    (X.prod Y).dim i = X.dim i * Y.dim i := by simp [dim, prod]

@[simp] lemma dim_sum (X Y : Frame ι) (i : ι) :
    (X.sum Y).dim i = X.dim i + Y.dim i := by simp [dim, sum]

end Frame

namespace Reg

abbrev mkOf (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : Reg ι :=
  .mk (.mk X)

/-- Product of registers. -/
abbrev prod (X Y : Reg ι) : Reg ι := .mk (X.toFrame.prod Y)
abbrev sum (X Y : Reg ι) : Reg ι := .mk (X.toFrame.sum Y)

abbrev const (ι X : Type) [Fintype X] [DecidableEq X] [Nonempty X] :
    Reg ι := mkOf fun _ => X

lemma dim_pos (X : Reg ι) (i : ι) : 0 < X.dim i :=
  Nat.cast_pos.mpr Fintype.card_pos

end Reg
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Metric
section

/-!
# Metric wire spaces

`IsometricGates X` expresses the compatibility of the metric with monoidal operations.
`Nice X` is an additional orthogonality property.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [∀ A, MetricSpace (X A)] [Wires X]

class IsometricGates : Prop where
  dist_run {A B} (g : (GateSystem.Gate A B)) (x y : X A) : dist (run g x) (run g y) = dist x y
  dist_pack_right {A B} (x y : X A) (z : X B) : dist ((Wiring.pack x z)) ((Wiring.pack y z)) = dist x y

export IsometricGates (dist_run dist_pack_right)
@[simp] alias projsch19137p0 := dist_run
@[simp] alias projsch19137p1 := dist_pack_right

class Nice : Prop where
  sq_pack {A B} (x y : X A) (x' y' : X B) :
    dist ((Wiring.pack x x')) ((Wiring.pack y y')) ^ 2 = dist x y ^ 2 + dist x' y' ^ 2

export Nice (sq_pack)

/-- Saturation property: swapping out a subsystem with an independent
reference copy tests closeness to being a product with that reference. -/
class Saturated : Prop where
  split {A B} (x : X ((GateSystem.pair A B))) (y : X B) :
    ∃ z : X A, dist x ((Wiring.pack z y)) ≤
      dist ((Wiring.pack x y)) (run ((GateSystem.seq assocG (GateSystem.seq (((GateSystem.par idG swapG))) (invG assocG)))) ((Wiring.pack x y)))

variable {X} [IsometricGates X] {A B : R}

@[simp] theorem dist_pack_left (z : X A) (x y : X B) :
    dist ((Wiring.pack z x)) ((Wiring.pack z y)) = dist x y := by
  rw [← dist_run swapG, run_swap, run_swap, dist_pack_right]

theorem dist_pack_le (x y : X A) (x' y' : X B) :
    dist ((Wiring.pack x x')) ((Wiring.pack y y')) ≤ dist x y + dist x' y' :=
  (dist_triangle _ ((Wiring.pack y x')) _).trans_eq (by simp)

theorem isometry_run (g : (GateSystem.Gate A B)) : Isometry (run g : X A → X B) :=
  Isometry.of_dist_eq (dist_run g)

theorem isometry_pack_left (z : X A) : Isometry (fun x : X B => (Wiring.pack z x)) :=
  Isometry.of_dist_eq (dist_pack_left z)

theorem isometry_pack_right (z : X B) : Isometry (fun x : X A => (Wiring.pack x z)) :=
  Isometry.of_dist_eq (fun x y => dist_pack_right x y _)

theorem continuous_run (g : (GateSystem.Gate A B)) :
    Continuous (run g : X A → X B) :=
  (isometry_run g).continuous

theorem continuous_pack :
    Continuous (fun p : X A × X B => (Wiring.pack p.1 p.2)) := by
  suffices LipschitzWith 2 (fun p : X A × X B => (Wiring.pack p.1 p.2)) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro p q
  apply (dist_pack_le _ _ _ _).trans
  rw [NNReal.coe_ofNat, two_mul]
  exact add_le_add (le_max_left _ _) (le_max_right _ _)

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

variable {I X Y Z T : Type}

/-- Surjectivity as column-vector operator. -/
def Surj [Fintype X] (A : Matrix Y X ℂ) : Prop := Function.Surjective A.mulVec

/-- Injectivity as column-vector operator. -/
def Inj [Fintype X] (A : Matrix Y X ℂ) : Prop := Function.Injective A.mulVec

lemma kron_mulVec [Fintype X] [Fintype Z] (A : Matrix Y X ℂ) (B : Matrix T Z ℂ)
    (v : X × Z → ℂ) (y : Y) (t : T) :
    ((A ⊗ₖ B) *ᵥ v) (y,t) = (A *ᵥ (fun x => (B *ᵥ (fun z => v (x,z))) t)) y := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, mul_assoc, Finset.mul_sum]

namespace Surj

variable [Fintype X] {A : Matrix Y X ℂ}

lemma one [DecidableEq X] : Surj (1 : Matrix X X ℂ) :=
  fun v => ⟨v, one_mulVec v⟩

lemma mul [Fintype Y] {B : Matrix Z Y ℂ} (hB : Surj B) (hA : Surj A) :
    Surj (B * A) := fun z => by
  obtain ⟨y,rfl⟩ := hB z
  obtain ⟨x,rfl⟩ := hA y
  exact ⟨x, (mulVec_mulVec ..).symm⟩

lemma rows (hA : Surj A) {f : Z → Y} (hf : Function.Injective f) :
    Surj (A.submatrix f id) := fun v => by
  obtain ⟨u,hu⟩ := hA (Function.extend f v 0)
  exact ⟨u, funext fun z => (congrFun hu (f z)).trans (hf.extend_apply ..)⟩

variable [Fintype Z] {B : Matrix T Z ℂ}

lemma kron (hA : Surj A) (hB : Surj B) : Surj (A ⊗ₖ B) := fun v => by
  choose u hu using fun t => hA (fun y => v (y,t))
  choose w hw using fun x => hB (fun t => u t x)
  refine ⟨Function.uncurry w, ?_⟩
  ext ⟨y,t⟩
  rw [kron_mulVec]
  simp [Function.uncurry, hw, hu]

lemma blocks (hA : Surj A) (hB : Surj B) : Surj (fromBlocks A 0 0 B) := fun v => by
  obtain ⟨a,ha⟩ := hA (v ∘ Sum.inl)
  obtain ⟨b,hb⟩ := hB (v ∘ Sum.inr)
  refine ⟨Sum.elim a b, ?_⟩
  simp [fromBlocks_mulVec, ha, hb]

end Surj

/-- A format of quantum ports, with vertical sites.
See module doc. -/
structure PortLayout where
  port : Type
  [fintype : Fintype port]
  [nonempty : Nonempty port]
  net : Layout ℝ port

instance fieldsch19155p0 : OAI.schProjectionType (@PortLayout.fintype) := @PortLayout.fintype
instance fieldsch19155p1 : OAI.schProjectionType (@PortLayout.nonempty) := @PortLayout.nonempty

namespace PortLayout

abbrev atom (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : PortLayout where
  port := X
  net := .atom y _

abbrev prod (m n : PortLayout) : PortLayout where
  port := m.port × n.port
  net := m.net.prod n.net

/-- The finite sites of a port layout, including zero. -/
def sites (m : PortLayout) : Finset ℝ := insert 0 m.net.finite_supp.toFinset

@[simp] theorem zero_mem_sites (m : PortLayout) : 0 ∈ m.sites := Finset.mem_insert_self ..

theorem mem_sites (m : PortLayout) (y : ℝ) :
    y ∈ m.sites ↔ y = 0 ∨ y ∈ m.net.supp := by simp [sites]

theorem sites_nonempty (m : PortLayout) : m.sites.Nonempty := ⟨0,m.zero_mem_sites⟩

def rad (m : PortLayout) : ℝ := m.sites.sup' m.sites_nonempty abs

theorem rad_le_iff (m : PortLayout) (r : ℝ) :
    m.rad ≤ r ↔ ∀ y ∈ m.sites, |y| ≤ r := Finset.sup'_le_iff _ _

theorem le_rad (m : PortLayout) {y : ℝ} (h : y ∈ m.sites) : |y| ≤ m.rad :=
  (m.rad_le_iff _).1 le_rfl y h

theorem rad_nonneg (m : PortLayout) : 0 ≤ m.rad :=
  (abs_nonneg _).trans (m.le_rad m.zero_mem_sites)

theorem rad_atom_le (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).rad ≤ |y| := by
  rw [rad_le_iff]
  intro z hz
  rcases (mem_sites ..).mp hz with rfl | hz
  · rw [abs_zero]; exact abs_nonneg _
  · have : z = y := Layout.supp_atom _ _ hz
    exact this ▸ le_rfl

theorem rad_prod_le (m n : PortLayout) :
    (m.prod n).rad ≤ max m.rad n.rad := by
  rw [rad_le_iff]
  intro z hz
  rcases (mem_sites ..).mp hz with rfl | hz
  · exact le_max_of_le_left (m.le_rad m.zero_mem_sites)
  rcases Layout.supp_prod _ _ hz with h|h
  · exact le_max_of_le_left (m.le_rad ((m.mem_sites z).mpr (.inr h)))
  · exact le_max_of_le_right (n.le_rad ((n.mem_sites z).mpr (.inr h)))

variable [Fintype I] (m : I → PortLayout)

def tagSites : Finset ℝ := Finset.univ.biUnion fun i => (m i).sites

theorem mem_tagSites {y : ℝ} : y ∈ tagSites m ↔ ∃ i, y ∈ (m i).sites := by
  simp [tagSites]

variable [Nonempty I]

theorem zero_mem_tagSites : 0 ∈ tagSites m := (mem_tagSites ..).mpr
  ⟨Classical.ofNonempty, zero_mem_sites _⟩

/-- Tagged direct sum port layout. A convenient implementation puts *all*
ports in parallel (inactive ports set to default) together with selectors at
every site (including zero). -/
abbrev sigma : PortLayout where
  port := (∀ i, (m i).port) × (tagSites m → I)
  net := (Layout.pi (fun i => (m i).net)).prod
    (Layout.shared (fun y : tagSites m => (y : ℝ)) I)

theorem sites_sigma_subset : (sigma m).sites ⊆ tagSites m := by
  intro y hy
  rcases (mem_sites ..).mp hy with rfl | hy
  · exact zero_mem_tagSites m
  rcases Layout.supp_prod _ _ hy with h|h
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    exact (mem_tagSites ..).mpr ⟨i,(mem_sites ..).mpr (.inr hi)⟩
  · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (Layout.supp_pi _ h)
    have : y = (z : ℝ) := Layout.supp_atom _ _ hz
    exact this ▸ z.2

theorem rad_sigma_le {r : ℝ} (h : ∀ i, (m i).rad ≤ r) : (sigma m).rad ≤ r := by
  rw [rad_le_iff]
  intro y hy
  obtain ⟨i,hi⟩ := (mem_tagSites ..).mp (sites_sigma_subset m hy)
  exact ((m i).le_rad hi).trans (h i)

/-- Including an active sector into a tagged sum. -/
def tag (i : I) (p : (m i).port) : (sigma m).port :=
  (Function.update (β := fun j => (m j).port) (fun _ => Classical.ofNonempty) i p,
    fun _ => i)

theorem tag_injective (i : I) : Function.Injective (tag m i) := by
  intro p q h
  have := congrArg (fun r : (sigma m).port => r.1 i) h
  simpa [tag] using this

theorem tag_sector {i j : I} {p : (m i).port} {q : (m j).port} {y : ℝ}
    (hy : y ∈ tagSites m)
    (h : (sigma m).net.rel y (tag m i p) (tag m j q)) : i = j :=
  h.2 ⟨y,hy⟩ rfl

theorem tag_rel (i : I) (p q : (m i).port) (y : ℝ) :
    (sigma m).net.rel y (tag m i p) (tag m i q) ↔ (m i).net.rel y p q := by
  constructor
  · intro h
    simpa [tag] using h.1 i
  · intro h
    refine ⟨fun j => ?_, fun _ _ => rfl⟩
    by_cases hj : j = i
    · subst j
      simpa [tag]
    · simp [tag, hj]

theorem tag_sigma_injective :
    Function.Injective (fun z : Σ i, (m i).port => tag m z.1 z.2) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change tag m i p = tag m j q at h
  have : i = j := tag_sector m (p := p) (q := q) (zero_mem_tagSites m)
    (by rw [h]; exact Layout.refl ..)
  subst j
  cases tag_injective m i h
  rfl

end PortLayout

/-- Presentation generator. -/
structure Gen (X : Type) where
  portLayout : PortLayout
  mat : Matrix X portLayout.port ℂ
  surj : Surj mat

namespace Gen

/-- Canonical extension of the identity matrix on a single leg to
a generator. -/
abbrev wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : Gen X where
  portLayout := .atom y X
  mat := (1 : Matrix X X ℂ)
  surj := Surj.one

lemma wire_mat (y : ℝ) (X : Type) [Fintype X] [Nonempty X] [DecidableEq X] :
    (wire y X).mat = (1 : Matrix X X ℂ) := by
  unfold wire
  congr!

abbrev prod (g : Gen X) (h : Gen Y) : Gen (X × Y) where
  portLayout := g.portLayout.prod h.portLayout
  mat := g.mat ⊗ₖ h.mat
  surj := g.surj.kron h.surj

abbrev push (g : Gen X) [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : Gen Y where
  portLayout := g.portLayout
  mat := M * g.mat
  surj := h.mul g.surj

abbrev rows (g : Gen X) (f : Y → X) (hf : Function.Injective f) : Gen Y where
  portLayout := g.portLayout
  mat := g.mat.submatrix f id
  surj := g.surj.rows hf

variable [Fintype I] [Nonempty I] {A : I → Type} (g : ∀ i, Gen (A i))

def sigmaMat : Matrix (Sigma A) (PortLayout.sigma (fun i => (g i).portLayout)).port ℂ :=
  Matrix.of fun z => Function.extend (PortLayout.tag _ z.1) ((g z.1).mat z.2) 0

theorem sigmaMat_mulVec (v : (PortLayout.sigma (fun i => (g i).portLayout)).port → ℂ)
    (i : I) (x : A i) :
    ((sigmaMat g) *ᵥ v) ⟨i,x⟩ = ((g i).mat *ᵥ (v ∘ PortLayout.tag (fun i => (g i).portLayout) i)) x := by
  unfold sigmaMat mulVec dotProduct
  dsimp
  symm
  apply Fintype.sum_of_injective _ (PortLayout.tag_injective (fun i => (g i).portLayout) i)
  · intro p hp
    rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply, zero_mul]
  · intro p
    rw [(PortLayout.tag_injective ..).extend_apply]

/-- Tagged direct sum. -/
abbrev sigma : Gen (Sigma A) where
  portLayout := PortLayout.sigma (fun i => (g i).portLayout)
  mat := sigmaMat g
  surj u := by
    let m := fun i => (g i).portLayout
    choose v hv using fun i => (g i).surj (fun x => u ⟨i,x⟩)
    let w := Function.extend (fun z : Σ i, (m i).port => PortLayout.tag m z.1 z.2)
      (fun z => v z.1 z.2) 0
    refine ⟨w,?_⟩
    ext ⟨i,x⟩
    have e : w ∘ PortLayout.tag m i = v i :=
      funext fun p => (PortLayout.tag_sigma_injective m).extend_apply (fun z => v z.1 z.2) 0 ⟨i,p⟩
    rw [sigmaMat_mulVec, e, hv]

theorem sigma_mat_tag (i : I) (x : A i) (p : (g i).portLayout.port) :
    (sigma g).mat ⟨i,x⟩ (PortLayout.tag (fun i => (g i).portLayout) i p) = (g i).mat x p :=
  (PortLayout.tag_injective (fun i => (g i).portLayout) i).extend_apply ((g i).mat x) 0 p

theorem sigma_mat_eq_zero (i : I) (x : A i) (q : (sigma g).portLayout.port)
    (hq : q ∉ Set.range (PortLayout.tag (fun i => (g i).portLayout) i)) :
    (sigma g).mat ⟨i,x⟩ q = 0 :=
  Function.extend_apply' (f := PortLayout.tag (fun i => (g i).portLayout) i) ((g i).mat x) 0 q hq

end Gen

/-- (Normal form of a) positive primitive presentation. -/
structure PP (X : Type) where
  K : Type
  [fintype : Fintype K]
  gen : Gen (K ⊕ X)

instance fieldsch19155p2 : OAI.schProjectionType (@PP.fintype) := @PP.fintype

/-- Generators are presentations with no equations. -/
abbrev Gen.pp (g : Gen X) : PP X where
  K := Empty
  gen := g.rows _ (Equiv.emptySum _ _).injective

namespace PP

abbrev portLayout (p : PP X) := p.gen.portLayout

/-- The conditioning rows. -/
abbrev cond (p : PP X) : Gen p.K :=
  p.gen.rows _ Sum.inl_injective

abbrev wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] : PP X :=
  (Gen.wire y X).pp

/-- Change output index type. -/
abbrev reindex (p : PP X) (e : X ≃ Y) : PP Y where
  K := p.K
  gen := p.gen.rows _ ((Equiv.refl _).sumCongr e.symm).injective

/-- Apply independent rows on the output. -/
abbrev push (p : PP X) [Fintype X] (M : Matrix Y X ℂ) (h : Surj M) : PP Y where
  K := p.K
  gen := p.gen.push (fromBlocks 1 0 0 M) (Surj.one.blocks h)

/-- Sigma sum with all-site tags. -/
abbrev sigma [Fintype I] [Nonempty I] {A : I → Type} (ps : ∀ i, PP (A i)) :
    PP (Sigma A) where
  K := Σ i, (ps i).K
  gen := (Gen.sigma fun i => (ps i).gen).rows _ (Equiv.sigmaSumDistrib _ _).symm.injective

/-- Bookkeeping for sums: false-left, true-right. -/
abbrev sides (p : PP X) (q : PP Y) (b : Bool) : PP (bif b then Y else X) :=
  Bool.rec (motive := fun b => PP (bif b then Y else X)) p q b

/-- Tagged sum. -/
abbrev sum (p : PP X) (q : PP Y) : PP (X ⊕ Y) :=
  (sigma (sides p q)).reindex (Equiv.sumEquivSigmaBool X Y).symm

/-- Bookkeeping for products. -/
def zip (K X J Y : Type) :
    ((K × (J ⊕ Y) ⊕ X × J) ⊕ X × Y) ≃ (K ⊕ X) × (J ⊕ Y) :=
  (Equiv.sumAssoc ..).trans <|
  ((Equiv.refl _).sumCongr (Equiv.prodSumDistrib ..).symm).trans <|
  (Equiv.sumProdDistrib ..).symm

/-- Canonical product: condition on the union of the two rectangular
strips of rows. This particular choice simplifies interchange laws. -/
abbrev prod [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) : PP (X × Y) where
  K := p.K × (q.K ⊕ Y) ⊕ X × q.K
  gen := (p.gen.prod q.gen).rows _ (zip ..).injective

/-- Prepend zeros. -/
def pad (K : Type) (x : X → ℂ) : K ⊕ X → ℂ := Sum.elim (0 : K → ℂ) x

/-- A solution with specified output. -/
def Sol (p : PP X) (v : p.portLayout.port → ℂ) (x : X → ℂ) : Prop :=
  p.gen.mat *ᵥ v = pad p.K x

/-- A column operator between port layouts that maps solutions to solutions
with specified output transformation. -/
def Action (p : PP X) (q : PP Y) [Fintype X] (M : Matrix Y X ℂ)
    (E : Matrix q.portLayout.port p.portLayout.port ℂ) : Prop :=
  ∀ ⦃v x⦄, p.Sol v x → q.Sol (E *ᵥ v) (M *ᵥ x)

end PP
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Admissibility
section

/-!
# Allowed register changes

For matrix sequences to define gates we use an inductive predicate
(`MatrixIso.OK`) rather than a single condition involving singular values of
composites and tensors; the predicate records that the gate is generated
by inexpensive invertible operations and scored diagonals.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type}

namespace MatrixIso

/-- Logarithmic op-norm cost is at most zero in the limit. -/
def Tight (u : Filter ι) (l : ι → ℝ) {X Y : Frame ι} (M : Mats Y X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ‖M i‖ ≤ Real.exp (ε / l i)

structure Admissible (u : Filter ι) (X : Frame ι) (s : ∀ i, X i → ℝ) : Prop where
  center : Tendsto (fun i => 𝔼 j, s i j) u (𝓝 0)
  bdd : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C

/-- Positive diagonal matrix sequence with prescribed scores. -/
def expDiag (l : ι → ℝ) (X : Frame ι) (s : ∀ i, X i → ℝ) : Mats X X :=
  fun i => diagonal (fun j => (Real.exp (s i j / l i) : ℂ))

inductive OK (u : Filter ι) (l : ι → ℝ) :
    (X Y : Reg ι) → Mats Y.toFrame X → Mats X.toFrame Y → Prop where
  | tight {X Y : Reg ι} {M : Mats Y.toFrame X.toFrame} {N : Mats X.toFrame Y.toFrame}
    (f : ∀ i, M i * N i = 1) (b : ∀ i, N i * M i = 1)
    (m : Tight u l M) (n : Tight u l N) : OK u l X Y M N
  | diag {X : Reg ι} {s} (h : Admissible u X s) :
      OK u l X X (expDiag l X s) (expDiag l X (-s))
  | seq {X Y Z M N P Q} (a : OK u l X Y M N) (b : OK u l Y Z P Q) :
      OK u l X Z (fun i => P i * M i) (fun i => N i * Q i)

variable {u : Filter ι} {l : ι → ℝ} {X Y Z : Reg ι}

lemma Admissible.neg {X : Frame ι} {s} (h : Admissible u X s) :
    Admissible u X (-s) where
  center := by simpa [Finset.expect_neg_distrib] using h.center.neg
  bdd := by simpa using h.bdd

lemma OK.forward {M N} (h : OK u l X Y M N) (i : ι) : M i * N i = 1 := by
  induction h with
  | tight f => exact f i
  | diag =>
    simp only [expDiag, diagonal_mul_diagonal, Pi.neg_apply, neg_div,
      ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  | @seq X Y Z M N P Q _ _ h g =>
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M i), h, Matrix.one_mul, g]

lemma OK.inv {M N} (h : OK u l X Y M N) : OK u l Y X N M := by
  induction h with
  | tight f b m n => exact .tight b f n m
  | diag a => simpa using OK.diag (l := l) a.neg
  | seq _ _ h g => exact g.seq h

lemma OK.backward {M N} (h : OK u l X Y M N) (i : ι) : N i * M i = 1 :=
  h.inv.forward i

lemma Tight.of_norm_le {A B : Frame ι} {M : Mats A B} (hl : ∀ i, 0 ≤ l i)
    (h : ∀ᶠ i in u, ‖M i‖ ≤ 1) : Tight u l M := fun _ he =>
  h.mono fun i hi => hi.trans (Real.one_le_exp (div_nonneg he.le (hl i)))

lemma Tight.par {A B C D : Frame ι} {M : Mats A B} {N : Mats C D}
    (h : Tight u l M) (g : Tight u l N) :
    Tight u l (X := B.prod D) (Y := A.prod C) (fun i => M i ⊗ₖ N i) := by
  intro ε he
  filter_upwards [h _ (half_pos he), g _ (half_pos he)] with i hi hj
  exact (l2_opNorm_kronecker_le ..).trans ((mul_le_mul hi hj (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add, ← add_div, add_halves]))

lemma OK.one (hl : ∀ i, 0 ≤ l i) (X : Reg ι) :
    OK u l X X (fun _ => 1) (fun _ => 1) :=
  let t : Tight u l (X := X) (Y := X) (fun _ => 1) :=
    Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
  .tight (fun _ => Matrix.mul_one _) (fun _ => Matrix.mul_one _) t t

lemma Admissible.fst {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (X.prod Z) (fun i a => s i a.1) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.par_one {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (X.prod Z) (Y.prod Z) (fun i => M i ⊗ₖ (1 : Matrix (Z i) _ ℂ))
      (fun i => N i ⊗ₖ (1 : Matrix (Z i) _ ℂ)) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (m.par t) (n.par t)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.fst Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma Admissible.snd {s} (h : Admissible u X s) (Z : Reg ι) :
    Admissible u (Z.prod X) (fun i a => s i a.2) := by
  constructor
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.center
  · simpa [← Finset.univ_product_univ, Finset.expect_product] using h.bdd

lemma OK.one_par {M N} (h : OK u l X Y M N) (hl : ∀ i, 0 ≤ l i) (Z : Reg ι) :
    OK u l (Z.prod X) (Z.prod Y) (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ M i)
      (fun i => (1 : Matrix (Z i) _ ℂ) ⊗ₖ N i) := by
  induction h with
  | tight f b m n =>
    have t : Tight u l (X := Z) (Y := Z) (fun _ => 1) :=
      Tight.of_norm_le hl (.of_forall fun _ => l2_opNorm_one_le)
    refine .tight (fun i => ?_) (fun i => ?_) (t.par m) (t.par n)
    · rw [← mul_kronecker_mul, Matrix.mul_one, f, one_kronecker_one]
    · rw [← mul_kronecker_mul, Matrix.mul_one, b, one_kronecker_one]
  | diag a =>
    convert OK.diag (l := l) (a.snd Z) using 1 <;>
      funext i <;>
      rw [expDiag, expDiag, ← diagonal_one, diagonal_kronecker_diagonal] <;> simp
  | seq _ _ h g =>
    simpa only [← mul_kronecker_mul, Matrix.mul_one] using h.seq g

lemma OK.par {V : Reg ι} {M N P Q} (h : OK u l X Y M N) (g : OK u l Z V P Q)
    (hl : ∀ i, 0 ≤ l i) :
    OK u l (X.prod Z) (Y.prod V) (fun i => M i ⊗ₖ P i) (fun i => N i ⊗ₖ Q i) := by
  simpa only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    using (h.par_one hl Z).seq (g.one_par hl Y)

end MatrixIso

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Center
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT Filter
open scoped unitInterval Topology

variable {R : Type*} [GateSystem R]
variable {X : R → Type*} [Wires X] [∀ A, MetricSpace (X A)]
variable {A B C : R}

def Balanced (x y : X A) : Prop :=
  dist ((Wiring.pack x x)) ((Wiring.pack y y)) ^ 2 = 2 * dist x y ^ 2

def pairing (x y : X A) (z w : X B) : ℝ :=
  (dist ((Wiring.pack x z)) ((Wiring.pack y w)) ^ 2 - dist x y ^ 2 - dist z w ^ 2) / 2

theorem sq_pack_eq (x y : X A) (z w : X B) :
    dist ((Wiring.pack x z)) ((Wiring.pack y w)) ^ 2 =
      dist x y ^ 2 + dist z w ^ 2 + 2 * pairing x y z w := by
  unfold pairing; ring

theorem balanced_iff (x y : X A) : Balanced x y ↔ pairing x y x y = 0 := by
  rw [Balanced, sq_pack_eq]
  constructor <;> intro h <;> linarith

theorem Balanced.refl (x : X A) : Balanced x x := by
  simp [Balanced]

theorem Balanced.symm {x y : X A} (h : Balanced x y) : Balanced y x := by
  rw [Balanced, dist_comm, dist_comm y x]
  exact h

variable [IsometricGates X]

theorem pairing_symm (x y : X A) (z w : X B) :
    pairing x y z w = pairing z w x y := by
  rw [pairing, pairing, ← dist_run swapG, run_swap, run_swap, sub_right_comm]

theorem pairing_le (x y : X A) (z w : X B) :
    pairing x y z w ≤ dist x y * dist z w := by
  unfold pairing
  linear_combination
    (pow_le_pow_left₀ dist_nonneg (dist_pack_le x y z w) 2) / 2

theorem Balanced.run {x y : X A} (h : Balanced x y) (g : (GateSystem.Gate A B)) :
    Balanced (run g x) (run g y) := by
  rw [Balanced, ← run_par, ← run_par, dist_run, dist_run]
  exact h

theorem isClosed_balanced (A : R) :
    IsClosed { p : X A × X A | Balanced p.1 p.2 } := by
  unfold Balanced
  apply isClosed_eq
  · have h : Continuous (fun x : X A => (Wiring.pack x x)) :=
      continuous_pack.comp (continuous_id.prodMk continuous_id)
    exact ((h.comp continuous_fst).dist (h.comp continuous_snd)).pow 2
  · fun_prop

section Geometry

variable [∀ A, Space (X A)]

theorem pack_chord_right (x y : X A) (t : I) (z : X B) :
    (Wiring.pack (chord x y t) z) = chord ((Wiring.pack x z)) ((Wiring.pack y z)) t :=
  (isometry_pack_right z).map_chord x y t

theorem pack_chord_left (x : X A) (z w : X B) (t : I) :
    (Wiring.pack x (chord z w t)) = chord ((Wiring.pack x z)) ((Wiring.pack x w)) t :=
  (isometry_pack_left x).map_chord z w t

private theorem joint_le (x y : X A) (z w : X B) (t : I) :
    dist ((Wiring.pack (chord x y t) (chord z w t))) ((Wiring.pack x z)) ≤ t * dist ((Wiring.pack x z)) ((Wiring.pack y w)) := by
  rw [dist_comm, pack_chord_right]
  have ht := unitInterval.nonneg t
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_pack_left, dist_pack_right, dist_comm z, dist_chord_left, pack_chord_left]
  have h := cn ((Wiring.pack y z)) ((Wiring.pack y w)) t ((Wiring.pack x z))
  rw [dist_pack_right, dist_pack_left] at h
  linear_combination (t : ℝ) * h

theorem chord_pack' (x y : X A) (z w : X B) (t : I) :
    chord ((Wiring.pack x z)) ((Wiring.pack y w)) t = (Wiring.pack (chord x y t) (chord z w t)) := by
  symm
  refine eq_chord (joint_le ..) ?_
  rw [dist_comm ((Wiring.pack x z))]
  simpa only [chord_symm, unitInterval.coe_symm_eq] using joint_le y x w z (σ t)

theorem parallelogram (x y : X A) (z w : X B) :
    dist ((Wiring.pack x z)) ((Wiring.pack y w)) ^ 2 + dist ((Wiring.pack x w)) ((Wiring.pack y z)) ^ 2 =
      2 * (dist x y ^ 2 + dist z w ^ 2) := by
  refine le_antisymm ?_ ?_
  · have h := (sq_nonneg _).trans
      (cn_joint ((Wiring.pack x z)) ((Wiring.pack x w)) ((Wiring.pack y w)) ((Wiring.pack y z)) halfTime)
    simp only [coe_halfTime, cross, dist_pack_right, dist_pack_left,
      dist_comm w z] at h
    linear_combination 4 * h
  · have h := cn_joint ((Wiring.pack x z)) ((Wiring.pack x w)) ((Wiring.pack y z)) ((Wiring.pack y w)) halfTime
    rw [← pack_chord_right, ← pack_chord_right] at h
    simp only [coe_halfTime, cross, dist_pack_right, dist_pack_left] at h
    linear_combination 4 * h

theorem pairing_neg (x y : X A) (z w : X B) :
    pairing x y w z = -pairing x y z w := by
  rw [pairing, pairing, dist_comm w z]
  linear_combination (parallelogram x y z w) / 2

theorem abs_pairing_le (x y : X A) (z w : X B) :
    |pairing x y z w| ≤ dist x y * dist z w := by
  refine abs_le.mpr ⟨neg_le.mp ?_, pairing_le ..⟩
  rw [← pairing_neg, dist_comm z w]
  exact pairing_le ..

omit [∀ A, Space (X A)] in
private theorem dist_acb (x y : X A) (z w : X B) (u v : X C) :
    dist ((Wiring.pack (((Wiring.pack x u))) z)) ((Wiring.pack (((Wiring.pack y v))) w)) =
    dist ((Wiring.pack (((Wiring.pack x z))) u)) ((Wiring.pack (((Wiring.pack y w))) v)) := by
  rw [← dist_run ((GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG swapG) (invG assocG))))]
  simp [run_seq]

/-- Box identity: algebraic elimination using three ways of applying the
parallelogram law to triples. -/
theorem pairing_pack (x y : X A) (z w : X B) (u v : X C) :
    pairing ((Wiring.pack x z)) ((Wiring.pack y w)) u v = pairing x y u v + pairing z w u v := by
  have h₂ := parallelogram ((Wiring.pack x u)) ((Wiring.pack y v)) z w
  rw [dist_acb x y z w u v, dist_acb x y w z u v] at h₂
  have re (z w : X B) (u v : X C) :
      dist ((Wiring.pack x (Wiring.pack z u))) ((Wiring.pack y (Wiring.pack w v))) = dist ((Wiring.pack (((Wiring.pack x z))) u)) ((Wiring.pack (((Wiring.pack y w))) v)) := by
    rw [← dist_run (invG assocG), run_inv_assoc, run_inv_assoc]
  have h₃ := parallelogram x y ((Wiring.pack z v)) ((Wiring.pack w u))
  rw [re, re] at h₃
  unfold pairing
  linear_combination
    (parallelogram ((Wiring.pack x z)) ((Wiring.pack y w)) u v + h₂ - h₃) / 4 -
      (parallelogram z w u v) / 2

theorem pairing_pack' (x y : X A) (z w : X B) (u v : X C) :
    pairing x y ((Wiring.pack z u)) ((Wiring.pack w v)) = pairing x y z w + pairing x y u v := by
  rw [pairing_symm, pairing_pack, pairing_symm z w, pairing_symm u v]

theorem pairing_double (x y : X A) :
    pairing ((Wiring.pack x x)) ((Wiring.pack y y)) ((Wiring.pack x x)) ((Wiring.pack y y)) = 4 * pairing x y x y := by
  rw [pairing_pack, pairing_pack']; ring

end Geometry

/-! ## Amplification -/

abbrev ampR (A : R) : ℕ → R
  | 0 => A
  | n+1 => (GateSystem.pair (ampR A n) (ampR A n))

def amp (x : X A) : (n : ℕ) → X (ampR A n)
  | 0 => x
  | n+1 => (Wiring.pack (amp x n) (amp x n))

variable [∀ A, Space (X A)]

theorem pairing_amp (x y : X A) (z w : X B) (n : ℕ) :
    pairing (amp x n) (amp y n) z w = 2 ^ n * pairing x y z w := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih => rw [pow_succ, amp, amp, pairing_pack, ih]; ring

theorem sq_amp (x y : X A) (n : ℕ) :
    dist (amp x n) (amp y n) ^ 2 =
      2 ^ n * (dist x y ^ 2 + (2 ^ n - 1) * pairing x y x y) := by
  induction n with
  | zero =>
    simp only [pow_zero, sub_self, zero_mul, add_zero, one_mul]
    rfl
  | succ n ih =>
    rw [pow_succ _ n, amp, amp, sq_pack_eq, pairing_amp, pairing_symm, pairing_amp, ih]
    ring

theorem tendsto_sq_amp (x y : X A) :
    Tendsto (fun n => (dist (amp x n) (amp y n) / 2 ^ n) ^ 2)
      atTop (𝓝 (pairing x y x y)) := by
  have h := tendsto_const_nhds (x := pairing x y x y) |>.add
    (tendsto_const_nhds (x := dist x y ^ 2 - pairing x y x y) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)))
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [div_pow, sq_amp]
  field_simp
  ring

theorem pairing_nonneg (x y : X A) : 0 ≤ pairing x y x y :=
  ge_of_tendsto' (tendsto_sq_amp ..) fun _ => sq_nonneg _

theorem Balanced.of_sq_le {x y : X A}
    (h : dist ((Wiring.pack x x)) ((Wiring.pack y y)) ^ 2 ≤ 2 * dist x y ^ 2) : Balanced x y := by
  rw [balanced_iff]
  rw [sq_pack_eq] at h
  linarith [pairing_nonneg x y]

theorem Balanced.dist_amp {x y : X A} (h : Balanced x y) (n : ℕ) :
    dist (amp x n) (amp y n) = (√2)^n * dist x y := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [sq_amp, (balanced_iff ..).mp h, mul_zero, add_zero, mul_pow,
    pow_right_comm (√2) n, Real.sq_sqrt (by norm_num)]

theorem Balanced.tendsto {x y : X A} (h : Balanced x y) :
    Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 0) := by
  have hs := tendsto_sq_amp x y
  rw [(balanced_iff ..).mp h] at hs
  have ht := hs.sqrt
  rw [Real.sqrt_zero] at ht
  exact ht.congr (fun n => Real.sqrt_sq (by positivity))

theorem Balanced.of_tendsto {x y : X A}
    (h : Tendsto (fun n => dist (amp x n) (amp y n) / 2 ^ n) atTop (𝓝 0)) :
    Balanced x y := by
  rw [balanced_iff]
  exact tendsto_nhds_unique (tendsto_sq_amp ..) (by simpa using h.pow 2)

theorem Balanced.of_bound {x y : X A} (M : ℝ)
    (h : ∀ n, dist (amp x n) (amp y n) ≤ (√2)^n * M) :
    Balanced x y := by
  apply Balanced.of_tendsto
  have hc : √2 / 2 < 1 := by
    rw [div_lt_one (by norm_num), Real.sqrt_lt' (by norm_num)]
    norm_num
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hc).mul_const M
  rw [zero_mul] at ht
  refine squeeze_zero (fun _ => by positivity) ?_ ht
  intro n
  rw [div_pow, div_mul_eq_mul_div]
  gcongr
  exact h n

/-! ## Calculus -/

theorem Balanced.pairing_zero {x y : X A} (h : Balanced x y) (z w : X B) :
    pairing x y z w = 0 := by
  have ht := h.tendsto.mul_const (dist z w)
  rw [zero_mul] at ht
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto' ht
  intro n
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
  nth_rw 1 [← abs_of_pos (show 0 < (2:ℝ)^n by positivity)]
  rw [← abs_mul, ← pairing_amp]
  exact abs_pairing_le ..

theorem Balanced.sq_pack_left {x y : X A} (h : Balanced x y) (z w : X B) :
    dist ((Wiring.pack x z)) ((Wiring.pack y w)) ^ 2 = dist x y ^ 2 + dist z w ^ 2 := by
  rw [sq_pack_eq, h.pairing_zero, mul_zero, add_zero]

theorem Balanced.sq_pack_right (x y : X A) {z w : X B} (h : Balanced z w) :
    dist ((Wiring.pack x z)) ((Wiring.pack y w)) ^ 2 = dist x y ^ 2 + dist z w ^ 2 := by
  rw [sq_pack_eq, pairing_symm, h.pairing_zero, mul_zero, add_zero]

theorem Balanced.trans {x y z : X A} (h : Balanced x y) (h' : Balanced y z) :
    Balanced x z := by
  apply Balanced.of_bound (dist x y + dist y z)
  intro n
  rw [mul_add, ← h.dist_amp, ← h'.dist_amp]
  exact dist_triangle ..

theorem Balanced.pack {x y : X A} {z w : X B} (h : Balanced x y) (h' : Balanced z w) :
    Balanced ((Wiring.pack x z)) ((Wiring.pack y w)) := by
  rw [balanced_iff, pairing_pack, h.pairing_zero, h'.pairing_zero, add_zero]

theorem amp_chord (x y : X A) (t : I) (n : ℕ) :
    amp (chord x y t) n = chord (amp x n) (amp y n) t := by
  induction n with
  | zero => rfl
  | succ n ih => rw [amp, amp, amp, chord_pack', ih]

theorem Balanced.chord {x y z w : X A} (h : Balanced x y) (h' : Balanced z w) (t : I) :
    Balanced (chord x z t) (chord y w t) := by
  apply Balanced.of_bound ((1 - (t : ℝ)) * dist x y + t * dist z w)
  intro n
  rw [amp_chord, amp_chord]
  refine (dist_chord_le ..).trans_eq ?_
  rw [h.dist_amp, h'.dist_amp]
  ring

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-! ## The core of a pointed rig -/

open CAT
open scoped unitInterval

variable {R : Type*} [GateSystem R]
variable (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)]

/-- Specified origins, compatible with tensor and preserved up to balance. -/
class Anchor where
  basePt (A) : X A
  base_unit : basePt unitR = vac
  base_pair (A B) : basePt ((GateSystem.pair A B)) = (Wiring.pack (basePt A) (basePt B))
  run_balanced {A B} (g : (GateSystem.Gate A B)) : Balanced (basePt B) (run g (basePt A))

export Anchor (basePt)

variable [Anchor X]

structure CoreState (A : R) where
  val : X A
  balanced : Balanced (basePt A) val

namespace CoreState

variable {X} {A B : R}

instance : CoeOut (CoreState X A) (X A) := ⟨val⟩

@[simp] theorem val_mk (x : X A) (h) :
    (⟨x,h⟩ : CoreState X A).val = x := rfl

theorem ext {x y : CoreState X A} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val : CoreState X A → X A) :=
  fun _ _ => CoreState.ext

instance : MetricSpace (CoreState X A) := .induced val val_injective inferInstance

@[simp] theorem dist_val (x y : CoreState X A) :
    dist x.val y.val = dist x y := rfl

theorem isometry_val : Isometry (val : CoreState X A → X A) :=
  Isometry.of_dist_eq dist_val

theorem continuous_val : Continuous (val : CoreState X A → X A) :=
  isometry_val.continuous

theorem mem_range {x : X A} :
    x ∈ Set.range val ↔ Balanced (basePt A) x :=
  ⟨by rintro ⟨x,rfl⟩; exact x.balanced, fun h => ⟨⟨x,h⟩,rfl⟩⟩

def origin (X : R → Type*) [Wires X] [∀ A, MetricSpace (X A)] [Anchor X]
    (A : R) : CoreState X A :=
  ⟨basePt A, .refl _⟩

@[simp] theorem val_origin : (origin X A).val = basePt A := rfl

instance : Nonempty (CoreState X A) := ⟨origin X A⟩

variable [IsometricGates X]

theorem isClosed_range : IsClosed (Set.range (val : CoreState X A → X A)) := by
  have hs : Set.range val = {x : X A | Balanced (basePt A) x} := Set.ext fun _ => mem_range
  rw [hs]
  exact (isClosed_balanced (X := X) A).preimage
    ((continuous_const (y := basePt A)).prodMk continuous_id)

instance [CompleteSpace (X A)] : CompleteSpace (CoreState X A) :=
  (completeSpace_iff_isComplete_range isometry_val.isUniformInducing).mpr
    isClosed_range.isComplete

variable [∀ A, Space (X A)]

theorem geoconvex_range : Geoconvex (Set.range (val : CoreState X A → X A)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ t
  apply mem_range.mpr
  simpa only [chord_same] using x.balanced.chord y.balanced t

instance : Space (CoreState X A) :=
  geoconvex_range.of_range isometry_val

@[simp] theorem val_chord (x y : CoreState X A) (t : I) :
    (chord x y t).val = chord x.val y.val t :=
  isometry_val.map_chord x y t

instance : Wires (CoreState X) where
  run g x := ⟨run g x.val, (Anchor.run_balanced g).trans (x.balanced.run g)⟩
  pack x y := ⟨(Wiring.pack x.val y.val), by rw [Anchor.base_pair]; exact x.balanced.pack y.balanced⟩
  vac := ⟨vac, by rw [Anchor.base_unit]; exact Balanced.refl _⟩
  run_id _ := val_injective (run_id _)
  run_inv g _ := val_injective (run_inv g _)
  run_inv' g _ := val_injective (run_inv' g _)
  run_seq g h _ := val_injective (run_seq g h _)
  run_par g h _ _ := val_injective (run_par g h _ _)
  run_swap _ _ := val_injective (run_swap _ _)
  run_assoc _ _ _ := val_injective (run_assoc _ _ _)
  run_left _ := val_injective (run_left _)
  run_right _ := val_injective (run_right _)

@[simp] theorem val_run (g : (GateSystem.Gate A B)) (x : CoreState X A) :
    (run g x).val = run g x.val := rfl

@[simp] theorem val_pack (x : CoreState X A) (y : CoreState X B) :
    ((Wiring.pack x y)).val = (Wiring.pack x.val y.val) := rfl

@[simp] theorem val_vac : (vac (X := CoreState X)).val = vac := rfl

theorem balanced_val (x y : CoreState X A) : Balanced x.val y.val :=
  x.balanced.symm.trans y.balanced

instance : IsometricGates (CoreState X) where
  dist_run g x y := dist_run g x.val y.val
  dist_pack_right x y z := dist_pack_right x.val y.val z.val

instance : Nice (CoreState X) where
  sq_pack x y x' y' := (balanced_val x y).sq_pack_left x'.val y'.val

theorem origin_unit : origin X unitR = vac :=
  val_injective Anchor.base_unit

theorem origin_pair (A B : R) : origin X ((GateSystem.pair A B)) = (Wiring.pack (origin X A) (origin X B)) :=
  val_injective (Anchor.base_pair A B)

end CoreState

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Interpolation
section

/-! Compatibility of circuits with circle interpolation. -/

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit
open CAT

/-- Circuits respect W centers. -/
class PreservesInterpolation {R : Type*} [GateSystem R] (X : R → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)] : Prop where
  wMap_run {A B : R} (g : (GateSystem.Gate A B)) : WMap (fun x : X A => run g x)
  wMap_pack {A B : R} : WMap₂ (fun (x : X A) (y : X B) => (Wiring.pack x y))

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorSolution
section

/-!
# Tensoring solutions of positive-primitive presentations

The column-kernel criterion: a solution of the tensor product becomes,
after multiplying by any generator row in one slot, a solution in the
other slot. Thus solution-preserving maps also lift right through tensor.
Careful: the equations themselves after this multiplication must also
vanish on every conditioned row.
-/

noncomputable section

open Function Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PP

variable {X Y Z T : Type}

section
variable [Fintype X] [Fintype Y] {p : PP X} {q : PP Y}

/-- With the input as a matrix, multiply along Y by a single row. -/
def col (q : PP Y) (j : q.K ⊕ Y) (v : T × q.portLayout.port → ℂ) (t : T) : ℂ :=
  (q.gen.mat *ᵥ (fun k => v (t, k))) j

def toCol (q : PP Y) (j : q.K ⊕ Y) (x : X × Y → ℂ) : X → ℂ :=
  Sum.elim (fun _ => 0) (fun y i => x (i, y)) j

theorem sol_prod (p : PP X) (q : PP Y)
    {v : (p.prod q).portLayout.port → ℂ} {x : X × Y → ℂ} :
    (p.prod q).Sol v x ↔ ∀ j, p.Sol (col q j v) (toCol q j x) := by
  simp only [Sol, funext_iff]

  let e : _ ≃ _ := zip p.K X q.K Y
  refine e.forall_congr_left.trans ?_
  rw [forall_comm (α := q.K ⊕ Y), Prod.forall]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change ((p.gen.mat ⊗ₖ q.gen.mat) *ᵥ v) (e (e.symm (i,j))) = _ ↔ _
  rw [e.apply_symm_apply, kron_mulVec]
  cases i <;> cases j <;> rfl

/-- Flipping the two factors. -/
theorem sol_prod_swap (p : PP X) (q : PP Y) (v : p.portLayout.port × q.portLayout.port → ℂ)
    (x : X × Y → ℂ) :
    (p.prod q).Sol v x ↔ (q.prod p).Sol (v ∘ Prod.swap) (x ∘ Prod.swap) := by
  rw [sol_prod, sol_prod]
  simp only [ Sol, funext_iff]
  rw [forall_comm]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have e : (p.gen.mat *ᵥ q.col j v) i = (q.gen.mat *ᵥ p.col i (v ∘ Prod.swap)) j := by
    simp only [col, mulVec, dotProduct, Function.comp_apply, Prod.swap_prod_mk, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm]
  rw [e]
  cases i <;> cases j <;> rfl

end

theorem col_kron [Fintype X]
    (q : PP Y) [DecidableEq q.portLayout.port] (j : q.K ⊕ Y)
    (E : Matrix Z X ℂ) (v : X × q.portLayout.port → ℂ) :
    q.col j ((E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) *ᵥ v)
      = E *ᵥ q.col j v := by
  funext z
  unfold col
  simp_rw [kron_mulVec, one_mulVec]
  simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_left_comm]

theorem toCol_kron [Fintype X] [Fintype Y] [DecidableEq Y]
    (q : PP Y) (j : q.K ⊕ Y) (M : Matrix Z X ℂ) (x : X × Y → ℂ) :
    q.toCol j ((M ⊗ₖ (1 : Matrix Y _ ℂ)) *ᵥ x) = M *ᵥ q.toCol j x := by
  cases j
  · exact (mulVec_zero M).symm
  · funext z; simp [toCol, kron_mulVec]

section

variable [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z]
variable {p : PP X} {r : PP Z}
variable {M : Matrix Z X ℂ} {E : Matrix r.portLayout.port p.portLayout.port ℂ}

/-- Lifting a row transformation to the tensor product. -/
theorem Action.prod_left (h : p.Action r M E) (q : PP Y) [DecidableEq q.portLayout.port] :
    (p.prod q).Action (r.prod q) (M ⊗ₖ (1 : Matrix Y _ ℂ))
      (E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) := by
  intro v x hsol
  rw [sol_prod] at hsol ⊢
  intro j
  rw [col_kron, toCol_kron]
  exact h (hsol j)

theorem prod_reflect (h : ∀ v x, p.Sol v x ↔ r.Sol (E *ᵥ v) (M *ᵥ x)) (q : PP Y)
    [DecidableEq q.portLayout.port]
    (v : (p.prod q).portLayout.port → ℂ) (x : X × Y → ℂ) :
    (p.prod q).Sol v x ↔
      (r.prod q).Sol ((E ⊗ₖ (1 : Matrix q.portLayout.port _ ℂ)) *ᵥ v)
        ((M ⊗ₖ (1 : Matrix Y _ ℂ)) *ᵥ x) := by
  rw [sol_prod, sol_prod]
  refine forall_congr' fun j => ?_
  rw [col_kron, toCol_kron]
  apply h

end

theorem sol_prod_assoc [Fintype X] [Fintype Y] [Fintype Z]
    (p : PP X) (q : PP Y) (r : PP Z)
    (v : (p.portLayout.port × q.portLayout.port) × r.portLayout.port → ℂ)
    (x : (X × Y) × Z → ℂ) :
    ((p.prod q).prod r).Sol v x ↔
    (p.prod (q.prod r)).Sol (fun a => v ((a.1,a.2.1),a.2.2)) (fun a => x ((a.1,a.2.1),a.2.2)) := by
  simp only [sol_prod]
  let e := zip q.K Y r.K Z
  refine Iff.trans ?_ e.forall_congr_left.symm
  rw [Prod.forall, forall_comm]

  refine forall_congr' fun i => forall_congr' fun j => ?_
  apply eq_iff_iff.mp
  congr 1
  · funext a
    symm
    change ((q.gen.mat ⊗ₖ r.gen.mat) *ᵥ (fun b => v ((a,b.1),b.2))) (e (e.symm (i,j))) = _
    rw [e.apply_symm_apply, kron_mulVec]
    rfl
  · cases i <;> cases j <;> rfl

theorem sol_prod_gen_right [Fintype X] [Fintype Y]
    (p : PP X) (g : Gen Y)
    (v : p.portLayout.port × g.portLayout.port → ℂ) (x : X × Y → ℂ) :
    (p.prod g.pp).Sol v x ↔
      ∀ y, p.Sol (fun a => (g.mat *ᵥ (fun b => v (a,b))) y) (fun i => x (i, y)) := by
  rw [sol_prod]
  constructor
  · exact fun h y => h (Sum.inr y)
  · rintro h (i|i)
    · cases i
    · exact h i

theorem sol_prod_wire_right [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PP X) (s : ℝ)
    (v : p.portLayout.port × Y → ℂ) (x : X × Y → ℂ) :
    (p.prod (wire s Y)).Sol v x ↔
      ∀ y, p.Sol (fun a => v (a,y)) (fun i => x (i, y)) := by
  unfold wire
  rw [sol_prod_gen_right]
  simp only [one_mulVec]

theorem sol_prod_gens [Fintype X] [Fintype Y]
    (f : Gen X) (g : Gen Y)
    (v : f.portLayout.port × g.portLayout.port → ℂ) (x : X × Y → ℂ) :
    (f.pp.prod g.pp).Sol v x ↔ (f.prod g).mat *ᵥ v = x := by
  rw [sol_prod_gen_right]
  have h {v x} : f.pp.Sol v x ↔ f.mat *ᵥ v = x := by
    simp only [Sol, funext_iff]
    exact ⟨fun h i => h (Sum.inr i), fun h => by
        rintro (i|i)
        · cases i
        · exact h i⟩
  simp_rw [h, funext_iff]
  rw [Prod.forall, forall_comm]
  exact forall_congr' fun i => forall_congr' fun j =>
    Eq.congr_left (kron_mulVec ..).symm

end PP
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
section

/-!
# Matrix isomorphisms under composition and tensor product
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

open Circuit

/-- Thermal parameters needed to say what the gates are. -/
structure ThermalScale (ι : Type) where
  U : Ultrafilter ι
  temp : ι → ℝ
  eps : ι → ℝ
  eps_pos : ∀ i, 0 < eps i
  eps_lim : Tendsto eps U (𝓝 0)
  temp_le : ∀ i, temp i ≤ eps i
  temp_pos : ∀ i, 0 < temp i

variable {ι : Type}

structure ThermalReg (w : ThermalScale ι) extends Reg ι

abbrev Reg.post (X : Reg ι) (w : ThermalScale ι) : ThermalReg w := ⟨X⟩

variable {w : ThermalScale ι}

instance : CoeFun (ThermalReg w) (fun _ => ι → Type) := ⟨fun X => X.idx⟩
instance : CoeOut (ThermalReg w) (Reg ι) := ⟨ThermalReg.toReg⟩

abbrev ThermalReg.mkOf (w : ThermalScale ι) (X : ι → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)] : ThermalReg w :=
  (Reg.mkOf X).post w

abbrev ThermalReg.const (w : ThermalScale ι) (X : Type)
    [Fintype X] [DecidableEq X] [Nonempty X] : ThermalReg w :=
  (Reg.const _ X).post w

abbrev ThermalReg.prod (X Y : ThermalReg w) : ThermalReg w :=
  (X.toReg.prod Y).post w

structure MatrixIso (X Y : ThermalReg w) where
  mat : Mats Y.toFrame X
  back : Mats X.toFrame Y
  ok : MatrixIso.OK w.U w.temp X Y mat back

namespace MatrixIso

variable {X Y Z V : ThermalReg w}

abbrev ident (X : ThermalReg w) : MatrixIso X X :=
  ⟨fun _ => 1, fun _ => 1, .one (fun i => (w.temp_pos i).le) _⟩

abbrev inv (d : MatrixIso X Y) : MatrixIso Y X :=
  ⟨d.back, d.mat, d.ok.inv⟩

abbrev seq (d : MatrixIso X Y) (e : MatrixIso Y Z) : MatrixIso X Z :=
  ⟨fun i => e.mat i * d.mat i, fun i => d.back i * e.back i, d.ok.seq e.ok⟩

abbrev par (d : MatrixIso X Y) (e : MatrixIso Z V) : MatrixIso (X.prod Z) (Y.prod V) :=
  ⟨fun i => d.mat i ⊗ₖ e.mat i, fun i => d.back i ⊗ₖ e.back i,
   d.ok.par e.ok (fun i => (w.temp_pos i).le)⟩

/-- Gate transporting column vectors along a family of bijections. -/
abbrev perm (e : ∀ i, X i ≃ Y i) : MatrixIso X Y :=
  ⟨fun i => (e i).pmat ℂ, fun i => (e i).symm.pmat ℂ,
   .tight (fun _ => Equiv.pmat_mul_symm _) (fun _ => Equiv.pmat_symm_mul _)
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))
      (.of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun _ => Equiv.norm_pmat_le _))⟩

instance : GateSystem (ThermalReg w) where
  pair := ThermalReg.prod
  Gate := MatrixIso
  idG := MatrixIso.ident _
  invG := inv
  seq := seq
  par := par
  unitR := .const _ Unit
  leftG := perm fun _ => .punitProd _
  rightG := perm fun _ => .prodPUnit _
  assocG := perm fun _ => .prodAssoc _ _ _
  swapG := perm fun _ => .prodComm _ _

@[simp] lemma forward (d : MatrixIso X Y) (i) : d.mat i * d.back i = 1 := d.ok.forward i
@[simp] lemma backward (d : MatrixIso X Y) (i) : d.back i * d.mat i = 1 := d.ok.backward i

lemma ext {d e : MatrixIso X Y} (h : d.mat = e.mat) : d = e := by
  have k : d.back = e.back := by
    funext i
    rw [← Matrix.mul_one (d.back i), ← e.forward i, ← Matrix.mul_assoc,
      ← h, backward, Matrix.one_mul]
  cases d; cases e; congr

@[simp] lemma mat_perm (e : ∀ i, X i ≃ Y i) (i) :
    (perm (X := X) (Y := Y) e).mat i = (e i).pmat ℂ := rfl
@[simp] lemma mat_idG (X : ThermalReg w) (i) : (idG : (GateSystem.Gate X X)).mat i = 1 := rfl
@[simp] lemma mat_seq (d : (GateSystem.Gate X Y)) (e : (GateSystem.Gate Y Z)) (i) :
    ((GateSystem.seq d e)).mat i = e.mat i * d.mat i := rfl
@[simp] lemma mat_par (d : (GateSystem.Gate X Y)) (e : (GateSystem.Gate Z V)) (i) :
    ((GateSystem.par d e)).mat i = d.mat i ⊗ₖ e.mat i := rfl

lemma mat_invG (d : (GateSystem.Gate X Y)) : (invG d).mat = d.back := rfl

@[simp] lemma mat_leftG (X : ThermalReg w) (i) :
    (leftG : (GateSystem.Gate _ X)).mat i = (Equiv.punitProd _).pmat ℂ := rfl

@[simp] lemma mat_rightG (X : ThermalReg w) (i) :
    (rightG : (GateSystem.Gate _ X)).mat i = (Equiv.prodPUnit _).pmat ℂ := rfl

@[simp] lemma mat_swapG (X Y : ThermalReg w) (i) :
    (swapG : (GateSystem.Gate (GateSystem.pair X Y) _)).mat i = (Equiv.prodComm _ _).pmat ℂ := rfl

@[simp] lemma mat_assocG (X Y Z : ThermalReg w) (i) :
    (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair X Y))) Z) _)).mat i = (Equiv.prodAssoc _ _ _).pmat ℂ := rfl

section Coherence
open OAI.NumberTheory.Transcendence.Groups

instance : Coherent (ThermalReg w) where
  ext {X Y d e} hall := by
    apply ext
    funext i
    let : Wires (fun X : ThermalReg w => X i → ℂ) := {
      run := fun g => (g.mat i).mulVec
      pack := fun x y => vecTensor x y
      vac := 1
      run_id := by intros; simp
      run_inv := by intros; rw [mulVec_mulVec, mat_invG, backward, one_mulVec]
      run_inv' := by intros; rw [mulVec_mulVec, mat_invG, forward, one_mulVec]
      run_seq := by intros; rw [mulVec_mulVec, mat_seq]
      run_par := by intros; rw [mat_par, kronecker_mulVec_vecTensor]
      run_swap := by
        intros; rw [mat_swapG, Equiv.pmat_mulVec]
        ext; exact mul_comm _ _
      run_assoc := by
        intros; rw [mat_assocG, Equiv.pmat_mulVec]
        ext; exact mul_assoc _ _ _
      run_left := by
        intros; rw [mat_leftG, Equiv.pmat_mulVec]
        ext; exact one_mul _
      run_right := by
        intros; rw [mat_rightG, Equiv.pmat_mulVec]
        ext; exact mul_one _
    }
    apply Matrix.ext_of_mulVec_single
    intro j
    refine hall (fun X => X i → ℂ) ?_ (Pi.single j _)

    exact {
      ctx := IsLinearMap ℂ
      self := fun _ => (LinearMap.id).isLinear
      run_ctx := fun g _ h => ((g.mat i).mulVecLin.comp (IsLinearMap.mk' _ h)).isLinear
      pack_left := fun y h => ((vecTensor.flip y).comp (IsLinearMap.mk' _ h)).isLinear
      pack_right := fun y h => ((vecTensor y).comp (IsLinearMap.mk' _ h)).isLinear
      by_pair := by
        intro _ _ _ _ _ hf hg h x
        induction x using vecTensor_induction with
        | tmul x y => exact h x y
        | add u v iu iv => rw [hf.map_add, hg.map_add, iu, iv]
      by_vac := by
        intro A f g hf hg h x
        change f 1 = g 1 at h
        have : x = x () • 1 := by ext ⟨⟩; exact (mul_one _).symm
        rw [this, hf.map_smul, hg.map_smul, h]
    }

end Coherence

/-- Diagonal gate scaling basis states. -/
def dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) : MatrixIso X X :=
  ⟨_, _, OK.diag h⟩

@[simp] lemma mat_dial (X : ThermalReg w) {s} (h : Admissible w.U X.toFrame s) :
    (dial X h).mat = expDiag w.temp X s := rfl

end MatrixIso
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowBlocks
section

/-!
# Rectangles of rows

Static algebra for the tensor defect comparison.
Given generators G on K+X and H on L+Y, look at PP on K×Y
by conditioning on (K+X)×L, vs conditioning only on K×L.
When G increases (enlarging X-row span), first system can only shrink.
-/

noncomputable section

open Function Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {K X L Y : Type}

/-- Shape of corner rows: the conditioning shape in a tensor product. -/
def cut (K X L Y : Type) :
    (((K ⊕ X) × L) ⊕ K × Y) → (K ⊕ X) × (L ⊕ Y)
  | Sum.inl (z,l) => (z, Sum.inl l)
  | Sum.inr (k,y) => (Sum.inl k, Sum.inr y)

/-- The corner rows are exactly the conditioning rows. -/
def cutEqv (K X L Y : Type) :
    (((K ⊕ X) × L) ⊕ K × Y) ≃ ((K × (L ⊕ Y)) ⊕ X × L) where
  toFun
    | Sum.inl (Sum.inl k,l) => Sum.inl (k, Sum.inl l)
    | Sum.inl (Sum.inr x,l) => Sum.inr (x,l)
    | Sum.inr (k,y) => Sum.inl (k, Sum.inr y)
  invFun
    | Sum.inl (k, Sum.inl l) => Sum.inl (Sum.inl k,l)
    | Sum.inl (k, Sum.inr y) => Sum.inr (k,y)
    | Sum.inr (x,l) => Sum.inl (Sum.inr x,l)
  left_inv := by rintro (⟨(_|_),_⟩|_) <;> rfl
  right_inv := by rintro (⟨_,(_|_)⟩|_) <;> rfl

theorem cut_eq : cut K X L Y =
    PP.zip K X L Y ∘ Sum.inl ∘ cutEqv K X L Y := by
  funext z
  rcases z with (⟨(_|_),_⟩|_) <;> rfl

theorem cut_injective : Injective (cut K X L Y) := by
  rw [cut_eq]
  exact (PP.zip ..).injective.comp (Sum.inl_injective.comp (cutEqv ..).injective)

/-- Rows in K×Y, conditioning on (K+X)×L. -/
abbrev photo [Fintype K] [Fintype X] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) : PP (K × Y) where
  K := (K ⊕ X) × L
  gen := (g.prod h).rows _ cut_injective

abbrev front (g : Gen (K ⊕ X)) : Gen K :=
  g.rows _ Sum.inl_injective

/-- Same outputs, conditioning only on K×L. -/
abbrev negative [Fintype K] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) : PP (K × Y) where
  K := K × L
  gen := ((front g).prod h).rows _ (Equiv.prodSumDistrib K L Y).symm.injective

lemma cond_photo [Fintype K] [Fintype X] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) :
    (photo g h).cond = g.prod (front h) := rfl

lemma cond_negative [Fintype K] [Fintype L]
    (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y)) :
    (negative g h).cond = (front g).prod (front h) := rfl

lemma gen_photo [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) :
    (photo p.gen q.gen).gen =
      ((p.prod q).cond.rows _ (cutEqv p.K X q.K Y).injective) := by
  suffices ∀ i a, (photo p.gen q.gen).gen.mat i a =
      (((p.prod q).cond.rows _ (cutEqv p.K X q.K Y).injective)).mat i a from by
    exact Gen.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq (Matrix.ext this)⟩
  rintro (⟨(_|_),_⟩|_) a <;> rfl

/-- Certificate that we enlarged the width of g, increasing row span
without changing span of conditioned rows K. -/
structure Lift [Fintype K] (g : Gen (K ⊕ X)) where
  Z : Type
  [fintype : Fintype Z]
  full : Matrix (K ⊕ Z) g.portLayout.port ℂ
  surj : Surj full
  sub : ∀ v, full *ᵥ v = 0 → g.mat *ᵥ v = 0
  rot : Matrix K K ℂ
  bij : Bijective rot.mulVec
  top : ∀ v, rot *ᵥ ((full *ᵥ v) ∘ Sum.inl) = (g.mat *ᵥ v) ∘ Sum.inl

instance fieldsch19333p0 : OAI.schProjectionType (@Lift.fintype) := @Lift.fintype

abbrev Lift.big [Fintype K] {g : Gen (K ⊕ X)} (c : Lift g) : Gen (K ⊕ c.Z) :=
  ⟨_, c.full, c.surj⟩

/-- Output basis change after enlarging in the first direction. -/
def Lift.spin [Fintype K] {g : Gen (K ⊕ X)} (c : Lift g) (Y : Type) :
    Matrix (K × Y) (K × Y) ℂ :=
  c.rot ⊗ₖ (1 : Matrix Y Y ℂ)

section

variable [Fintype K] [Fintype Y] {g : Gen (K ⊕ X)} (c : Lift g)

theorem Lift.spin_apply (x : K × Y → ℂ) (k : K) (y : Y) :
    (c.spin Y *ᵥ x) (k,y) = (c.rot *ᵥ (fun t => x (t,y))) k := by
  simp only [Lift.spin, kron_mulVec, one_mulVec]

theorem Lift.surj_spin : Surj (c.spin Y) :=
  Surj.kron c.bij.surjective Surj.one

end

variable [Fintype K] [Fintype L] {g : Gen (K ⊕ X)} {h : Gen (L ⊕ Y)}

def col {A : Type} (h : Gen (L ⊕ Y)) (v : A × h.portLayout.port → ℂ)
    (j : L ⊕ Y) (a : A) : ℂ := (h.mat *ᵥ (fun b => v (a,b))) j

def image (g : Gen (K ⊕ X)) (h : Gen (L ⊕ Y))
    (v : g.portLayout.port × h.portLayout.port → ℂ) (p : K × Y) : ℂ :=
  (g.mat *ᵥ col h v (Sum.inr p.2)) (Sum.inl p.1)

theorem photo_iff [Fintype X] (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (photo g h).Sol v x ↔
      (∀ l, g.mat *ᵥ col h v (Sum.inl l) = 0) ∧ image g h v = x := by
  rw [PP.Sol, funext_iff, Sum.forall]
  apply and_congr
  · erw [Prod.forall, forall_comm]
    exact forall_congr' fun l => Iff.trans
      (forall_congr' fun z => Eq.congr_left (kron_mulVec g.mat h.mat v z (Sum.inl l))) funext_iff.symm
  · refine Iff.trans (forall_congr' ?_) funext_iff.symm
    rintro ⟨k,y⟩
    exact Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl k) (Sum.inr y))

theorem negative_iff (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (negative g h).Sol v x ↔
      (∀ l, (g.mat *ᵥ col h v (Sum.inl l)) ∘ Sum.inl = 0) ∧ image g h v = x := by
  rw [PP.Sol, funext_iff, Sum.forall]
  apply and_congr
  · erw [Prod.forall, forall_comm]
    exact forall_congr' fun l => Iff.trans
      (forall_congr' fun z => Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl z) (Sum.inl l))) funext_iff.symm
  · refine Iff.trans (forall_congr' ?_) funext_iff.symm
    rintro ⟨k,y⟩
    exact Eq.congr_left (kron_mulVec g.mat h.mat v (Sum.inl k) (Sum.inr y))

theorem photo_implies_negative [Fintype X] (v : g.portLayout.port × h.portLayout.port → ℂ)
    (x : K × Y → ℂ) : (photo g h).Sol v x → (negative g h).Sol v x := by
  rw [photo_iff, negative_iff]
  exact fun ⟨a,b⟩ => ⟨fun l => by rw [a]; rfl, b⟩

omit [Fintype L] in
theorem Lift.image_big [Fintype Y] (c : Lift g) (v : g.portLayout.port × h.portLayout.port → ℂ) :
    c.spin Y *ᵥ image c.big h v = image g h v := by
  ext ⟨k,y⟩
  rw [c.spin_apply]
  exact congrFun (c.top (col h v (Sum.inr y))) k

private theorem pushed {A B : Type} [Fintype A] (p : PP A)
    (M : Matrix B A ℂ) (h : Surj M) (v : p.portLayout.port → ℂ) (x : B → ℂ) :
    (p.push M h).Sol v x ↔ ∃ y, p.Sol v y ∧ M *ᵥ y = x := by
  simp only [PP.Sol, PP.push, Gen.push, ← mulVec_mulVec, fromBlocks_mulVec]

  simp only [one_mulVec, zero_mulVec, zero_add, add_zero]
  constructor
  · intro h
    exact ⟨_, funext (by rintro (i|i); exact congrFun h (Sum.inl i); rfl),
      funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨y,e,rfl⟩
    rw [e]
    rfl

theorem Lift.photo_implies [Fintype X] [Fintype Y] (c : Lift g)
    (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    ((photo c.big h).push _ c.surj_spin).Sol v x → (photo g h).Sol v x := by
  rw [pushed]
  rintro ⟨y, t, rfl⟩
  rw [photo_iff] at t ⊢
  exact ⟨fun l => c.sub _ (t.1 l), by rw [← t.2, c.image_big]⟩

theorem Lift.implies_negative [Fintype Y] (c : Lift g)
    (v : g.portLayout.port × h.portLayout.port → ℂ) (x : K × Y → ℂ) :
    (negative g h).Sol v x → ((negative c.big h).push _ c.surj_spin).Sol v x := by
  rw [negative_iff, pushed]
  rintro ⟨t,rfl⟩
  refine ⟨_, ?_, c.image_big v⟩
  rw [negative_iff]
  refine ⟨fun l => c.bij.injective ?_, rfl⟩
  rw [mulVec_zero]
  exact (c.top _).trans (t l)

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation
section

/-!
# Permutation gates

For a circuit consisting of `MatrixIso.perm` gates, composite action is also
a permutation gate. We can reduce gate equality on such circuits to
elementwise agreement on labels (`door!`). For state equality,
`Circuit.Tactic` offers `state_circuit` turning into gate equality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Circuit

namespace MatrixIso

variable {ι : Type} {w : ThermalScale ι} {A B C D : ThermalReg w}

lemma perm_idG :
    (idG : (GateSystem.Gate A A)) = perm (fun _ => Equiv.refl _) :=
  ext (funext (fun _ => Equiv.pmat_refl.symm))

lemma perm_seq (e : ∀ i, A i ≃ B i) (f : ∀ i, B i ≃ C i) :
    ((GateSystem.seq (perm e) ((perm f : (GateSystem.Gate B C)))) : (GateSystem.Gate A C)) =
      perm (fun i => (e i).trans (f i)) :=
  ext (funext fun i => (Equiv.pmat_trans (e i) (f i)).symm)

lemma perm_par (e : ∀ i, A i ≃ C i) (f : ∀ i, B i ≃ D i) :
    ((GateSystem.par (perm e) (perm f)) : (GateSystem.Gate (GateSystem.pair A B) (GateSystem.pair C D))) =
      perm (fun i => (e i).prodCongr (f i)) :=
  ext (funext fun i => (Equiv.pmat_prodCongr (e i) (f i)).symm)

lemma perm_invG (e : ∀ i, A i ≃ B i) :
    (invG (perm e) : (GateSystem.Gate B A)) = perm (fun i => (e i).symm) := rfl

lemma perm_swapG :
    (swapG : (GateSystem.Gate (GateSystem.pair A B) _)) = perm (fun _ => Equiv.prodComm _ _) := rfl

lemma perm_assocG :
    (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair A B))) C) _)) = perm (fun _ => Equiv.prodAssoc _ _ _) := rfl

lemma perm_leftG :
    (leftG : (GateSystem.Gate _ A)) = perm (fun _ => Equiv.punitProd _) := rfl

lemma perm_rightG :
    (rightG : (GateSystem.Gate _ A)) = perm (fun _ => Equiv.prodPUnit _) := rfl

lemma perm_ext {e f : ∀ i, A i ≃ B i} (h : ∀ i x, e i x = f i x) :
    (perm e : (GateSystem.Gate A B)) = perm f :=
  congrArg _ (funext fun i => Equiv.ext (h i))

namespace PermTrace

-- checker lemmas
lemma leaf (A B : ThermalReg w) (e : ∀ i, A i ≃ B i) : (perm e : (GateSystem.Gate A B)) = perm e := rfl

lemma stepSeq {g : (GateSystem.Gate A B)} {h : (GateSystem.Gate B C)} {e f} (p : g = perm e) (q : h = perm f) :
    (GateSystem.seq g h) = perm (fun i => (e i).trans (f i)) := by rw [p, q, perm_seq]

lemma stepPar {g : (GateSystem.Gate A B)} {h : (GateSystem.Gate C D)} {e f} (p : g = perm e) (q : h = perm f) :
    (GateSystem.par g h) = perm (fun i => (e i).prodCongr (f i)) := by rw [p, q, perm_par]

lemma stepInv {g : (GateSystem.Gate A B)} {e} (p : g = perm e) :
    invG g = perm (fun i => (e i).symm) := by rw [p, perm_invG]

lemma finish {g h : (GateSystem.Gate A B)} {e f} (p : g = perm e) (q : h = perm f)
    (agree : ∀ i x, e i x = f i x) :
    g = h :=
  p.trans ((perm_ext agree).trans q.symm)

end PermTrace

end MatrixIso

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.CenterMap
section

/-!
# Centering respects W

A pointwise balanced displacement between loops induces a balanced
displacement of centers. Indeed apply submean to parallel powers.
Thus `CoreState` inherits the disk structures.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT MeasureTheory

variable {R : Type*} [GateSystem R] {X : R → Type*}
variable [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X]
variable [∀ A, WSpace (X A)] [PreservesInterpolation X] {A : R}

theorem wMap_amp (n : ℕ) : WMap (fun x : X A => amp x n) := by
  induction n with
  | zero =>
    change WMap (fun x : X A => x)
    exact ⟨continuous_id, fun _ _ h => congrArg _ (ContinuousMap.ext h)⟩
  | succ n ih =>
    have hw : WMap (fun y : X (ampR A n) => (Wiring.pack y y)) := {
      continuous := continuous_pack.comp (continuous_id.prodMk continuous_id)
      map := fun u v h => PreservesInterpolation.wMap_pack.map u u v h
    }
    exact hw.comp ih

variable [∀ A, Space (X A)]

theorem balanced_wCenter (u v : C(Circle, X A))
    (h : ∀ z, Balanced (u z) (v z)) : Balanced (wCenter u) (wCenter v) := by
  apply Balanced.of_bound (∫ z, dist (u z) (v z) ∂circleMeasure)
  intro n
  let tr (p : C(Circle, X A)) : C(Circle, X (ampR A n)) :=
    ⟨fun z => amp (p z) n, (wMap_amp n).continuous.comp p.continuous⟩
  have he (p : C(Circle, X A)) : amp (wCenter p) n = wCenter (tr p) :=
    (wMap_amp n).map _ _ (fun _ => rfl)
  rw [he, he]
  refine (dist_wCenter_le ..).trans_eq ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => (h z).dist_amp n)

variable [Anchor X]

namespace CoreState

omit [IsometricGates X] [∀ A, WSpace (X A)] [PreservesInterpolation X] [∀ A, Space (X A)] in
def loopVal (u : C(Circle, CoreState X A)) : C(Circle, X A) :=
  ⟨fun z => (u z).val, continuous_val.comp u.continuous⟩

instance : WSpace (CoreState X A) where
  wCenter u := ⟨wCenter (loopVal u), by
    rw [← wCenter_const (basePt A)]
    exact balanced_wCenter _ _ (fun z => (u z).balanced)⟩
  wCenter_const x := val_injective (wCenter_const x.val)
  dist_wCenter_le u v := dist_wCenter_le (loopVal u) (loopVal v)

theorem wMap_val : WMap (val : CoreState X A → X A) where
  continuous := continuous_val
  map u v h := congrArg wCenter (show loopVal u = v from ContinuousMap.ext h)

instance [DiskSpace (X A)] : DiskSpace (CoreState X A) :=
  wMap_val.disk val_injective

instance : PreservesInterpolation (CoreState X) where
  wMap_run g := {
    continuous := continuous_run _
    map := fun u v h => val_injective <|
      (PreservesInterpolation.wMap_run g).map (loopVal u) (loopVal v) (fun z => congrArg val (h z))
  }
  wMap_pack := {
    continuous := continuous_pack
    map := fun u v w h => val_injective <|
      PreservesInterpolation.wMap_pack.map (loopVal u) (loopVal v) (loopVal w)
        (fun z => congrArg val (h z))
  }

end CoreState

end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Subfamily
section

/-!
# Subsystems

Restriction to an invariant family subsets yields a wire family again.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit

open CAT

variable {R : Type*} [GateSystem R]

structure Subfamily (X : R → Type*) [Wires X] where
  carrier (A : R) : Set (X A)
  pack_mem {A B : R} {x : X A} {y : X B} :
    x ∈ carrier A → y ∈ carrier B → (Wiring.pack x y) ∈ carrier ((GateSystem.pair A B))
  run_mem {A B : R} (g : (GateSystem.Gate A B)) {x : X A} : x ∈ carrier A → run g x ∈ carrier B
  vac_mem : vac ∈ carrier unitR

namespace Subfamily

variable {X : R → Type*} [Wires X]

def obj (F : Subfamily X) (A : R) := ↥(F.carrier A)

variable {F : Subfamily X} {A B : R}

instance : Wires F.obj where
  pack x y := ⟨(Wiring.pack x.1 y.1), F.pack_mem x.2 y.2⟩
  run g x := ⟨run g x.1, F.run_mem g x.2⟩
  vac := ⟨vac, F.vac_mem⟩
  run_id x := Subtype.ext (run_id x.1)
  run_inv g x := Subtype.ext (run_inv g x.1)
  run_inv' g x := Subtype.ext (run_inv' g x.1)
  run_seq g h x := Subtype.ext (run_seq g h x.1)
  run_par g h x y := Subtype.ext (run_par g h x.1 y.1)
  run_swap x y := Subtype.ext (run_swap x.1 y.1)
  run_assoc x y z := Subtype.ext (run_assoc x.1 y.1 z.1)
  run_left x := Subtype.ext (run_left x.1)
  run_right x := Subtype.ext (run_right x.1)

lemma val_run (g : (GateSystem.Gate A B)) (x : F.obj A) : (run g x).1 = run g x.1 := rfl
lemma val_pack (x : F.obj A) (y : F.obj B) : ((Wiring.pack x y)).1 = (Wiring.pack x.1 y.1) := rfl
lemma val_vac : (vac (X := F.obj)).1 = vac := rfl

variable [∀ A, MetricSpace (X A)]

instance : MetricSpace (F.obj A) := inferInstanceAs (MetricSpace (F.carrier A))

instance [IsometricGates X] : IsometricGates F.obj where
  dist_run g x y := dist_run g x.1 y.1
  dist_pack_right x y z := dist_pack_right x.1 y.1 z.1

instance [Nice X] : Nice F.obj where
  sq_pack x y z w := sq_pack x.1 y.1 z.1 w.1

theorem isometry_val : Isometry (fun x : F.obj A => x.1) :=
  Isometry.of_dist_eq fun _ _ => rfl

variable [∀ A, Space (X A)] [∀ A, WSpace (X A)]

class Round (F : Subfamily X) : Prop where
  closed (A : R) : IsClosed (F.carrier A)
  geo (A : R) : Geoconvex (F.carrier A)
  wet (A : R) : WClosed (F.carrier A)

variable [Round F]

instance [CompleteSpace (X A)] : CompleteSpace (F.obj A) :=
  (Round.closed A).completeSpace_coe
instance : Space (F.obj A) := (Round.geo A).space
instance : WSpace (F.obj A) := (Round.wet A).space
instance [DiskSpace (X A)] : DiskSpace (F.obj A) := (Round.wet A).disk

theorem wMap_val : WMap (fun x : F.obj A => x.1) :=
  (Round.wet A).wMap_val

def loopMap (u : C(Circle, F.obj A)) : C(Circle, X A) :=
  ⟨_, isometry_val.continuous.comp u.continuous⟩

lemma val_wCenter (u : C(Circle, F.obj A)) :
    (wCenter u).1 = wCenter (loopMap u) := rfl

instance [IsometricGates X] [PreservesInterpolation X] : PreservesInterpolation F.obj where
  wMap_run g :=
    ⟨continuous_run g, fun u v h => Subtype.ext
      ((PreservesInterpolation.wMap_run g).map (loopMap u) (loopMap v) (fun z => congrArg Subtype.val (h z)))⟩
  wMap_pack :=
    ⟨continuous_pack, fun u v w h => Subtype.ext
      (PreservesInterpolation.wMap_pack.map (loopMap u) (loopMap v) (loopMap w)
        (fun z => congrArg Subtype.val (h z)))⟩

end Subfamily
end OAI.NumberTheory.Transcendence.Schanuel.Circuit

end
end
end
