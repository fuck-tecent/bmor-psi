import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part047Crossing
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Mobile.Basic
section

/-!
# The mobile sensor

This development centers on a finite obstruction, `MobilePrinciple`, for arithmetic
matrices implementing operations along short paths. It is an abstraction
and variant of parts of the sensor constructions in the manuscripts.
Instead of a sheaf with many readers and a class of allowed loops or
extensions, it talks about matrices simulating the transportation of a
single mobile register to and from a probe where a reading can be made.

* There are two vertices, base (`false`) and probe (`true`). `B` is a
  basis index for a local system, same at both vertices.
* A `World` contains complex comparison matrices `P` (Betti → de Rham),
  and arithmetic moves in both directions, one per index in `B`.
  Moves should be thought of as linear combinations of the operations
  on a register induced by parallel transport along paths; outgoing
  ideal paths should give a basis of readings on combining with the
  coordinate reader at the probe.
* `Samples` provides the inputs to be detected using the register. It
  contains torsion labels `λ` at a level `n`, and de Rham vectors `η`
  polynomial in parameters. At an archimedean place the quantity we
  care about is `W=P^{-1}η+λ`, with some lift to characteristic zero.
* Good behavior consists of having sufficiently many distinct values of
  `W`, and being able to simulate the ideal paths. Both require a control
  on precision.
* `Collapse` is a strategy ending with labels occupying few parallel
  hyperplanes. There are two ways to descend: by tiny shifts of labels
  after archimedean Galois transfer, or by p-adic identification of worlds.
  The archimedean steps, including the last, require the ability to localize
  the moves.
* The principle says that, with appropriate sizes, good behavior is
  incompatible with such a strategy.

Norm bounds are entrywise, using natural logs. Unit bounds on parameters
mean norm ≤ 1, not necessarily units of the local ring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox

/-- Global scales, independent of world and sample data. -/
structure Config where
  /-- complexity scale; assumed sufficiently large -/
  s : ℕ
  /-- basic interpolation scale -/
  k : ℕ
  /-- torsion level -/
  n : ℕ
  /-- lower-order bit scale -/
  ℓ : ℝ

namespace Config

variable (c : Config)

structure Valid (B : Type) [Fintype B] : Prop where
  b_pos : 0 < Fintype.card B
  b_le : Fintype.card B ≤ c.s
  k_ge : exp ((c.s:ℝ)^1000) ≤ c.k
  n_ge : exp ((c.s:ℝ)^250) ≤ c.n
  n_le : (c.n:ℝ) ≤ exp c.ℓ
  ell_ge : (c.k:ℝ) ^ (Fintype.card B + 10) ≤ c.ℓ

/-- joint degree, also sample count along one axis -/
def D (B : Type) [Fintype B] : ℕ :=
  200 * Fintype.card B * c.k

def goodPrec : ℝ := (c.k:ℝ)^1000 * c.ℓ

def stepPrec (H : ℝ) : ℝ := exp ((c.s:ℝ)^10) * H

def rankRatio : ℝ := exp (- ((c.s:ℝ)^50))

def mass : ℝ := exp (- ((c.s:ℝ)^2))

def maxDepth : ℝ := exp (2 * (c.s:ℝ)^2)

def frameBound : ℝ := (c.s:ℝ)^200

def tiny : ℝ := exp (- ((c.s:ℝ)^250))

def planeCount : ℝ := (c.k:ℝ) ^ (1 - (c.s:ℝ)⁻¹)

end Config

abbrev Joint (B : Type) [Fintype B] (c : Config) :=
  Mon (B ⊕ B ⊕ B) (c.D B)

abbrev Sample (B : Type) [Fintype B] (c : Config) :=
  B → Fin (c.D B)

/-- Arithmetic data of the moves.

`J` is an auxiliary index. Each position at a vertex has a handle, a
frame for the local system modulo `n`. Moving between positions transports
torsion elements by identifying the frames.

The matrix of a move acts on the auxiliary and joint monomial indices:
we use total degree on a mobile register plus two memory registers. Our
convention is forwards: evaluation vectors of monomials should go to
linear combinations of evaluation vectors of monomials as columns.
-/
structure World (B : Type) [Fintype B] [DecidableEq B] (c : Config) (J : Type) where
  P : Bool → GL B ℂ
  r : B
  handle : Bool → J → GL B (ZMod c.n)
  Param : Type
  /-- indexed by source vertex (so `false` means outbound move) and path choice -/
  move : Bool → B → Matrix (J × Joint B c) (J × Joint B c) (MvPolynomial Param qbar)
  /-- height charge -/
  H : ℝ

/-- Labels together with de Rham vectors, indexed by samples. -/
structure Samples (B : Type) [Fintype B] (c : Config) where
  label : Sample B c → B → ZMod c.n
  Param : Type
  η : Sample B c → B → MvPolynomial Param qbar

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

def World.atPlace (w : World B c J) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : w.Param → K) (v : Bool) (a : B) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  (w.move v a).map (MvPolynomial.eval₂Hom σ u)

def Samples.atPlace (z : Samples B c) {K : Type} [CommSemiring K]
    (σ : qbar →+* K) (u : z.Param → K) (s : Sample B c) (i : B) : K :=
  MvPolynomial.eval₂Hom σ u (z.η s i)

/-! ### Conventions -/

def UnitBound {ι K : Type} [Norm K] (u : ι → K) : Prop :=
  ∀ i, ‖u i‖ ≤ 1

abbrev refHom : qbar →+* ℂ := qbar.val.toRingHom

def conjHom (g : GQ) : qbar →+* ℂ :=
  refHom.comp g.toRingEquiv.toRingHom

def GLBound {K : Type} [CommRing K] [Norm K] (r : ℝ) (g : GL B K) : Prop :=
  (∀ i j, ‖g.val i j‖ ≤ exp r) ∧ (∀ i j, ‖(g⁻¹).val i j‖ ≤ exp r)

abbrev glCast (K : Type) [CommRing K] : GL B ℤ →* GL B K :=
  GeneralLinearGroup.map (Int.castRingHom K)

def reduce (n : ℕ) (v : B → ℤ) : B → ZMod n :=
  fun i => (v i : ZMod n)

def frac (n : ℕ) (v : B → ℤ) : B → ℂ :=
  fun i => (v i : ℂ) / n

def registerMat (c : Config) {K : Type} [CommRing K] (T : Matrix B B K) :
    Matrix (Joint B c) (Joint B c) K :=
  affMat (c.D B) (Matrix.fromBlocks T 0 0 1) 0

/-- The de Rham transport for an integral path action. -/
def World.action (w : World B c J) (v : Bool) (T : GL B ℤ) : GL B ℂ :=
  w.P (!v) * glCast ℂ T * (w.P v)⁻¹

/-- Absolute allowed rank for a single move. -/
def Config.moveRank (c : Config) (B : Type) [Fintype B] [DecidableEq B]
    (J : Type) [Fintype J] : ℝ :=
  c.rankRatio * Fintype.card (J × Joint B c)

/-! ### Good behavior -/

/-- Ideal matrix: permutation of positions times substitution by transport. -/
def World.ideal [DecidableEq J] (w : World B c J) (v : Bool) (T : GL B ℤ) (p : Equiv.Perm J) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j => if i.1 = p j.1 then
    registerMat c (w.action v T).val i.2 j.2 else 0

/-- Span test for the transported readers. -/
def reads (r : B) (T : B → GL B ℤ) : Matrix B B ℂ :=
  .of fun a i => ((T a).val r i : ℂ)

/-- Simultaneous simulation of outward and return paths (inverse permutations).
No bound is needed on the chosen parameters. -/
def World.Good [DecidableEq J] [Fintype J] (w : World B c J) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J) (u : w.Param → ℂ),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

def SumPoint (P : GL B ℂ) (n : ℕ) (η : B → ℂ) (x : B → ℤ) : B → ℂ :=
  (P⁻¹).val *ᵥ η + frac n x

def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)

/-! ### Localization

Near any move we ask for a matrix supported on short transports. For
simplicity they are differences of local frames, chosen one per position;
thus a block of the matrix is supported on *one* path action. We need
no bound on the scalars multiplying these path substitutions.
-/

def World.fromFrames (w : World B c J) (v : Bool)
    (F : Bool → J → GL B ℤ) (U : Matrix J J ℂ) :
    Matrix (J × Joint B c) (J × Joint B c) ℂ :=
  Matrix.of fun i j =>
    U i.1 j.1 * registerMat c (w.action v (F (!v) i.1 * (F v j.1)⁻¹)).val i.2 j.2

def World.Localizes [Fintype J] (w : World B c J) : Prop :=
  ∀ u, UnitBound u → ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound c.frameBound (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-c.stepPrec w.H) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

/-! ### Finite-system identifications -/

/-- Reindex the positions in another world by `p`. The finite register change
at the base must be `g`. Allow another such change `g'` at the probe and
a common change of source frame `h`. -/
def HandleMatch (w w' : World B c J) (g : GL B (ZMod c.n))
    (p : Bool → Equiv.Perm J) : Prop :=
  ∃ g' h : GL B (ZMod c.n),
    (∀ i, w'.handle false (p false i) * h = g * w.handle false i) ∧
    (∀ i, w'.handle true (p true i) * h = g' * w.handle true i) ∧
    ∀ x : B → ZMod c.n, (g'.val *ᵥ x) w'.r = x w.r

def reindexed {K : Type} (p : Bool → Equiv.Perm J) (v : Bool)
    (A : Matrix (J × Joint B c) (J × Joint B c) K) :
    Matrix (J × Joint B c) (J × Joint B c) K :=
  Matrix.of fun i j => A (p (!v) i.1, i.2) (p v j.1, j.2)

/-- Return to the reference complex world after conjugation. -/
def World.Remarks (w : World B c J) (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∃ p : Bool → Equiv.Perm J,
    HandleMatch w w g p ∧
    ∀ u, UnitBound u → ∃ u', UnitBound u' ∧
      ∀ v a, w.atPlace (conjHom σ) u v a =
        reindexed p v (w.atPlace refHom u' v a)

/-! ### Sample transitions -/

/-- Terminal test: applying σ and returning to reference complex markings
squeezes all the points into a few parallel hyperplanes. -/
def Terminal (z : Samples B c) (P : GL B ℂ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u →
    ∃ (x : Sample B c → B → ℤ) (f : B → ℂ) (values : Finset ℂ),
      (∀ s, reduce c.n (x s) = g.val *ᵥ z.label s) ∧
      (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.frameBound) ∧
      f ≠ 0 ∧ (values.card : ℝ) ≤ c.planeCount ∧
      ∀ s, f ⬝ᵥ SumPoint P c.n (z.atPlace (conjHom σ) u s) (x s) ∈ values

/-- Tiny relabeling after conjugation. Change de Rham vectors in the
opposite direction so the sum points are preserved to high precision. -/
def Tiny (z z' : Samples B c) (P : GL B ℂ) (H : ℝ)
    (σ : GQ) (g : GL B (ZMod c.n)) : Prop :=
  ∀ u, UnitBound u → ∃ (u' : z'.Param → ℂ) (d : Sample B c → B → ℤ),
    (∀ s, g.val *ᵥ z.label s + reduce c.n (d s) = z'.label s) ∧
    (∀ s i, ‖frac c.n (d s) i‖ ≤ c.tiny) ∧
    ∀ s i,
      ‖z'.atPlace refHom u' s i -
        (z.atPlace (conjHom σ) u s i - (P.val *ᵥ frac c.n (d s)) i)‖ ≤
        exp (-c.stepPrec H)

/-! ### Nonarchimedean transitions -/

section

variable {K : Type} [NormedField K]

open scoped Kronecker

/-- Compare moves between two worlds, in (possibly) different embeddings.
`D` is the de Rham change, `g` the base finite change. -/
def MoveBridge [DecidableEq J] [Fintype J] (w w' : World B c J) (σ τ : qbar →+* K)
    (D : Bool → GL B K) (g : GL B (ZMod c.n)) : Prop :=
  (∀ v, GLBound c.ℓ (D v)) ∧
  (∀ x : B → K, ((D true).val *ᵥ x) w'.r = x w.r) ∧
  ∃ p : Bool → Equiv.Perm J, HandleMatch w w' g p ∧
    ∀ u, UnitBound u → ∃ u', ∀ v a,
      MatSmall (-c.stepPrec w.H)
        (((1 : Matrix J J K) ⊗ₖ registerMat c (D (!v)).val) *
            w.atPlace σ u v a -
          reindexed p v (w'.atPlace τ u' v a) *
            ((1 : Matrix J J K) ⊗ₖ registerMat c (D v).val))

def SampleBridge (z z' : Samples B c) (σ τ : qbar →+* K)
    (D : GL B K) (g : GL B (ZMod c.n)) (H : ℝ) : Prop :=
  (∀ s, z'.label s = g.val *ᵥ z.label s) ∧
  ∀ u, UnitBound u → ∃ u', ∀ s i,
    ‖z'.atPlace τ u' s i - (D.val *ᵥ z.atPlace σ u s) i‖ ≤
      exp (-c.stepPrec H)

def Bridge [DecidableEq J] [Fintype J] (w w' : World B c J) (z z' : Samples B c)
    (σ : qbar →+* K) : Prop :=
  ∃ (τ : qbar →+* K) (D : Bool → GL B K) (g : GL B (ZMod c.n)),
    MoveBridge w w' σ τ D g ∧ SampleBridge z z' σ τ (D false) g w.H

end

end OAI.NumberTheory.Transcendence.Mobile

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Spec
section

/-! # The mobile sensor: statement -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open MatrixApprox

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

/-! ### Admissible data -/

/-- Use local height bounds on actual specializations over the complete fields. -/
def Charge (H : ℝ) (Bound : Emb qbar → ℝ → Prop) : Prop :=
  ∃ h : Emb qbar → ℝ, Emb.light h ∧ (∀ v, 0 ≤ h v) ∧ Emb.mean qbar h ≤ H ∧
    ∀ v, Bound v (h v)

structure World.Valid [Fintype J] (w : World B c J) : Prop where
  P_bound : ∀ v, GLBound c.s (w.P v)
  reader : ∀ x : B → ℂ, ((w.P true).val *ᵥ x) w.r = x w.r
  H_ge : c.goodPrec ≤ w.H
  height : Charge w.H fun v h =>
    ∀ u, UnitBound u → ∀ p a, MatSmall h (w.atPlace v.cHom u p a)

def Samples.Valid (z : Samples B c) : Prop :=
  Charge c.ℓ fun v h =>
    ∀ u, UnitBound u → ∀ s i, ‖z.atPlace v.cHom u s i‖ ≤ exp h

/-! ### The collapse game -/

variable [Fintype J] [DecidableEq J]

/-- Strategy tree of depth `d`, including one final terminal test at
each leaf. At each step the player chooses a positive-mass set of embeddings
and continues at all of them (independently). -/
def Collapse (w : World B c J) (z : Samples B c) : ℕ → Prop
  | 0 => w.Valid ∧ z.Valid ∧ w.Localizes ∧ Often c.mass fun σ =>
      ∃ g, w.Remarks σ g ∧ Terminal z (w.P false) σ g
  | d+1 => w.Valid ∧ z.Valid ∧ (
      (w.Localizes ∧ Often c.mass (fun σ =>
        ∃ g z', w.Remarks σ g ∧ Tiny z z' (w.P false) w.H σ g ∧ Collapse w z' d))
      ∨ ∃ (p : ℕ) (_ : Fact p.Prime) (σ : qbar →+* ℂ_[p]), Often c.mass fun a =>
        ∃ w' z', Bridge w w' z z' (σ.comp a.toRingEquiv.toRingHom) ∧ Collapse w' z' d)

/-- The mobile sensor obstruction. -/
def MobilePrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.Good → z.Good (w.P false) →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d

/-! ### Amplified good behavior (for quantitation)

A variant less demanding on good precision versus grid separation.
The labels themselves must be very small, and the moves must permit a
second, finer localization (with larger frames) at the good parameters.
-/

/-- Same as the move simulation in `Good`, at specified parameters. -/
def World.GoodAt (w : World B c J) (u : w.Param → ℂ) : Prop :=
  ∃ (T : B → GL B ℤ) (p : B → Equiv.Perm J),
    (∀ a, GLBound c.s (T a)) ∧
    (∃ L : Matrix B B ℂ, MatSmall c.s L ∧ L * reads w.r T = 1) ∧
    (∀ a i, w.handle true (p a i) = glCast _ (T a) * w.handle false i) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u false a)
        (w.ideal false (T a) (p a))) ∧
    (∀ a, Near (c.moveRank B J) (-c.goodPrec) (w.atPlace refHom u true a)
        (w.ideal true (T a)⁻¹ (p a).symm))

/-- The approximation in `Localizes`, at specified parameters and budgets. -/
def World.LocalAt (w : World B c J) (u : w.Param → ℂ) (frame precision : ℝ) : Prop :=
  ∃ F : Bool → J → GL B ℤ,
    (∀ v i, GLBound frame (F v i)) ∧
    ∀ v a, ∃ U : Matrix J J ℂ,
      (∀ i j, U i j ≠ 0 →
        glCast _ (F (!v) i * (F v j)⁻¹) = w.handle (!v) i * (w.handle v j)⁻¹) ∧
      Near (c.moveRank B J) (-precision) (w.atPlace refHom u v a)
        (w.fromFrames v F U)

def World.GoodAmp (w : World B c J) (F U : ℝ) : Prop :=
  ∃ u : w.Param → ℂ, w.GoodAt u ∧
    (∀ v a, MatSmall U (w.atPlace refHom u v a)) ∧
    w.LocalAt u F ((c.k:ℝ)^100 * U)

def Samples.GoodAmp (z : Samples B c) (P : GL B ℂ) (F U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp (-100 * F)) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)

structure Config.ValidAmp (c : Config) (F U : ℝ) : Prop where
  frame : (c.s:ℝ)^250 ≤ F
  level : exp (100 * F) ≤ c.n
  ample : c.goodPrec ≤ U

/-- The amplified mobile sensor obstruction. -/
def AmpPrinciple : Prop :=
  ∃ S : ℕ,
    ∀ (B : Type) [Fintype B] [DecidableEq B] (c : Config), S ≤ c.s → c.Valid B →
    ∀ F U, c.ValidAmp F U →
    ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      (Fintype.card J : ℝ) ≤ exp c.ℓ →
    ∀ (w : World B c J) (z : Samples B c), w.GoodAmp F U → z.GoodAmp (w.P false) F U →
    ∀ d : ℕ, (d : ℝ) ≤ c.maxDepth → ¬ Collapse w z d

end OAI.NumberTheory.Transcendence.Mobile

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Graph
section

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix hiding mul_inv_rev
open MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

section Skew

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Division-free parametrization of the kernel. -/
def skew (f x y : B → R) : B → R :=
  (f ⬝ᵥ x) • y - (f ⬝ᵥ y) • x

theorem dotProduct_skew (f x y : B → R) : f ⬝ᵥ skew f x y = 0 := by
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, mul_comm, sub_self]

theorem map_skew (σ : R →+* S) (f x y : B → R) :
    σ ∘ (skew f x y) = skew (σ ∘ f) (σ ∘ x) (σ ∘ y) := by
  funext i
  simp [skew, dotProduct]

theorem exists_skew_eq {K : Type*} [Field K] {f : B → K} (hf : f ≠ 0)
    {v : B → K} (hv : f ⬝ᵥ v = 0) : ∃ x y, skew f x y = v := by
  classical
  obtain ⟨i, hi : f i ≠ 0⟩ := Function.ne_iff.mp hf
  exact ⟨Pi.single i (f i)⁻¹, v, by simp [skew, hi, hv]⟩

end Skew
section Norm

variable {K : Type} [NormedField K] {r s : ℝ}

theorem norm_dot_le_exp {x y : B → K} (hx : ∀ i, ‖x i‖ ≤ exp r)
    (hy : ∀ i, ‖y i‖ ≤ exp s) :
    ‖x ⬝ᵥ y‖ ≤ exp (r + s + log (Fintype.card B)) :=
  norm_sum_le_exp fun i => norm_mul_le_exp (hx i) (hy i)

theorem norm_sub_le_exp {x y : K} (hx : ‖x‖ ≤ exp r) (hy : ‖y‖ ≤ exp s) :
    ‖x - y‖ ≤ exp (max r s + 1) :=
  sub_eq_add_neg x y ▸ norm_add_le_exp hx (by simpa only [norm_neg] using hy)

private theorem norm_mul_of_unit {x y : K} (hx : ‖x‖ ≤ exp r)
    (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ exp r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg x) hy).trans hx

theorem norm_skew {f x y : B → K} (hf : ∀ i, ‖f i‖ ≤ exp r)
    (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp (r + log (Fintype.card B) + 1) := by
  have h {z : B → K} (hz : UnitBound z) :=
    norm_sum_le_exp fun i => norm_mul_of_unit (hf i) (hz i)
  simpa only [max_self] using!
    norm_sub_le_exp (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

theorem norm_skew_ultra [IsUltrametricDist K] {f x y : B → K}
    (hf : ∀ i, ‖f i‖ ≤ exp r) (hx : UnitBound x) (hy : UnitBound y) (i : B) :
    ‖skew f x y i‖ ≤ exp r := by
  have h {z : B → K} (hz : UnitBound z) : ‖f ⬝ᵥ z‖ ≤ exp r :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun i _ =>
      norm_mul_of_unit (hf i) (hz i)
  rw [skew, Pi.sub_apply, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
  rw [norm_neg]
  exact max_le (norm_mul_of_unit (h hx) (hy i)) (norm_mul_of_unit (h hy) (hx i))

end Norm

variable {τ : Type} [Fintype τ]

abbrev Labels (B : Type) [Fintype B] (c : Config) :=
  Sample B c → B → ZMod c.n

/-- Sample family. One parameter tuple chooses a single linear form in
the span of the rows of `F`. The de Rham inputs, attached to different
samples, belong to the common kernel. -/
def family (c : Config) (F : Matrix τ B qbar) (l : Labels B c) : Samples B c where
  label := l
  Param := τ ⊕ (Sample B c × Bool × B)
  η s := skew
    ((fun i => X (Sum.inl i)) ᵥ* F.map C)
    (fun i => X (Sum.inr (s, false, i))) (fun i => X (Sum.inr (s, true, i)))

variable {c : Config} {l : Labels B c}

section Formula
variable {F : Matrix τ B qbar} {K : Type} [Field K]
variable (σ : qbar →+* K)

@[simp] theorem family_label (F : Matrix τ B qbar) (l : Labels B c) :
    (family c F l).label = l := rfl

private theorem family_apply (u : (family c F l).Param → K) (s : Sample B c) :
    (family c F l).atPlace σ u s =
      skew ((fun i => u (Sum.inl i)) ᵥ* F.map σ)
        (fun i => u (Sum.inr (s, false, i))) (fun i => u (Sum.inr (s, true, i))) := by
  change τ ⊕ (Sample B c × Bool × B) → K at u
  change eval₂Hom σ u ∘ skew _ _ _ = _
  rw [map_skew]
  congr 1 <;> funext i <;>
    simp only [Function.comp_apply, vecMul, dotProduct, map_apply, map_sum, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]

/-- Even for degenerate parameter evaluations there is a genuine hyperplane
from the series containing all the inputs, assuming the series has one. -/
theorem family_dot (hF : F ≠ 0) (u : (family c F l).Param → K) :
    ∃ t : τ → K, t ᵥ* F.map σ ≠ 0 ∧ ∀ s,
      (t ᵥ* F.map σ) ⬝ᵥ ((family c F l).atPlace σ u s) = 0 := by
  classical
  simp only [family_apply]
  by_cases h : (fun i => u (Sum.inl i)) ᵥ* F.map σ ≠ 0
  · exact ⟨_, h, fun s => dotProduct_skew ..⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, F i j ≠ 0 := by
    by_contra! h0
    exact hF (Matrix.ext h0)
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · rw [single_vecMul, one_smul]
    exact Function.ne_iff.mpr ⟨j, (map_ne_zero σ).mpr hij⟩
  · simp [not_ne_iff.mp h, skew]

theorem family_surj (l : Labels B c)
    {t : τ → K} (ht : t ᵥ* F.map σ ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (t ᵥ* F.map σ) ⬝ᵥ v s = 0) :
    ∃ u, (family c F l).atPlace σ u = v := by
  choose x y h using fun s => exists_skew_eq ht (hv s)
  use Sum.elim t (fun i => cond i.2.1 (y i.1 i.2.2) (x i.1 i.2.2))
  funext s
  erw [family_apply]
  exact h s

end Formula

section Size
variable {F : Matrix τ B qbar} {K : Type} [NormedField K]
variable (σ : qbar →+* K)
variable {u : (family c F l).Param → K} {r : ℝ}

theorem family_bound (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤
      exp (r + log (Fintype.card τ) + log (Fintype.card B) + 1) := by
  rw [family_apply]
  refine norm_skew ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact norm_sum_le_exp fun j => norm_mul_of_unit (hF _ _) (hu _)

theorem family_bound_ultra [IsUltrametricDist K]
    (hF : ∀ i j, ‖σ (F i j)‖ ≤ exp r) (hu : UnitBound u)
    (s : Sample B c) (j : B) :
    ‖(family c F l).atPlace σ u s j‖ ≤ exp r := by
  rw [family_apply]
  refine norm_skew_ultra ?_ (fun i => hu _) (fun i => hu _) _
  intro i
  rw [vecMul, dotProduct_comm]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le fun j _ =>
    norm_mul_of_unit (hF _ _) (hu _)

end Size

/-- Singleton hyperplane series. -/
abbrev graph (c : Config) (f : B → qbar) : Labels B c → Samples B c :=
  family c (replicateRow Unit f)

variable {f : B → qbar}

section Graph
variable {K : Type} [Field K]
variable (σ : qbar →+* K)

theorem graph_dot (u : (graph c f l).Param → K) (s : Sample B c) :
    (σ ∘ f) ⬝ᵥ (graph c f l).atPlace σ u s = 0 := by
  rw [family_apply, show
      (fun i => u (Sum.inl i)) ᵥ* (replicateRow Unit f).map σ =
        u (Sum.inl ()) • (σ ∘ f)
      by ext; simp [vecMul, dotProduct]]
  rw [skew, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

omit [Fintype B] in
theorem postcomp_ne_zero (hf : f ≠ 0) : σ ∘ f ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
  exact Function.ne_iff.mpr ⟨i, (map_ne_zero σ).mpr hi⟩

theorem graph_surj (l : Labels B c) (hf : f ≠ 0) {v : Sample B c → B → K}
    (hv : ∀ s, (σ ∘ f) ⬝ᵥ v s = 0) :
    ∃ u, (graph c f l).atPlace σ u = v := by
  have e : (1 : Unit → K) ᵥ* (replicateRow Unit f).map σ = σ ∘ f := by
    ext; simp [vecMul, dotProduct]
  refine family_surj (t := 1) σ l ?_ ?_
  · exact e ▸ postcomp_ne_zero σ hf
  · exact e ▸ hv

end Graph

section Projection

variable {K : Type} [NormedField K] {g : B → K}

/-- A coordinate correction into the hyperplane. -/
theorem correct (w : B → K) {i : B} (hi : g i ≠ 0) :
    ∃ v, g ⬝ᵥ v = 0 ∧ (∀ j, j ≠ i → v j = w j) ∧
      ∀ j, ‖v j - w j‖ ≤ ‖(g ⬝ᵥ w) / g i‖ := by
  classical
  refine ⟨w - Pi.single i ((g ⬝ᵥ w) / g i), ?_, ?_, ?_⟩
  · rw [dotProduct_sub, dotProduct_single, mul_div_cancel₀ _ hi, sub_self]
  · intro j h
    simp [h]
  · intro j
    by_cases h : j = i <;> simp [h]
    positivity

end Projection

variable [DecidableEq B]

theorem P_sumPoint (P : GL B ℂ) (n : ℕ) (z : B → ℂ) (x : B → ℤ) :
    P.val *ᵥ SumPoint P n z x = z + P.val *ᵥ frac n x := by
  rw [SumPoint, mulVec_add, mulVec_mulVec, Units.mul_inv, one_mulVec]

private theorem reflection {f : B → ℂ} (hf : f ≠ 0) :
    ∃ (i : B) (T : GL B ℂ), GLBound 0 T ∧
      ∀ v, f ⬝ᵥ v = (-f i) * (T.val *ᵥ v) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hf
  have : Nonempty B := ⟨k⟩
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun i => ‖f i‖) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_implies] at hi
  have hpos : 0 < ‖f i‖ := (norm_pos_iff.mpr (show f k ≠ 0 from hk)).trans_le (hi k)
  have hn := norm_pos_iff.mp hpos
  let g := (-f i)⁻¹ • f
  have he : g i = -1 := by simp [g, hn]
  let T := updateRow 1 i g
  have ht (x) : T *ᵥ x = x + Pi.single i (g ⬝ᵥ x - x i) := by
    unfold T
    rw [updateRow_mulVec, one_mulVec]
    ext j
    by_cases h : j = i <;> simp [h]
  have ht2 : T * T = 1 := by
    apply mulVec_injective
    funext x
    rw [← mulVec_mulVec, one_mulVec]
    unfold T at ht ⊢
    rw [updateRow_mulVec, one_mulVec, ht, dotProduct_add, dotProduct_single, he]
    ext j
    by_cases h : j = i <;> simp [h]
  have hb : MatSmall 0 T := by
    intro j k
    unfold T
    rw [Real.exp_zero]
    rcases eq_or_ne j i with rfl|h
    · rw [updateRow_self]
      simp only [g, Pi.smul_apply, smul_eq_mul, norm_div, norm_neg, ← div_eq_inv_mul]
      exact (div_le_one hpos).mpr (hi k)
    · rw [updateRow_ne h, Matrix.one_apply]
      split <;> simp
  refine ⟨i, ⟨T, T, ht2, ht2⟩, ⟨hb, hb⟩, fun v => ?_⟩
  change _ = (-f i) * (T i ⬝ᵥ v)
  unfold T g
  rw [updateRow_self, smul_dotProduct, smul_eq_mul, mul_inv_cancel_left₀ (neg_ne_zero.mpr hn)]

/-- Good grid condition with invertible well-conditioned coordinates.
The parameters `r U` control lift size and grid separation. -/
def Samples.GridAligned (z : Samples B c) (P : GL B ℂ) (r U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp r) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)

theorem Samples.GridAligned.good {z : Samples B c} {P : GL B ℂ}
    (h : z.GridAligned P c.s c.ℓ) : z.Good P := by
  obtain ⟨u, x, M, g, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨u, x, M.val, g, h1, h2, h3, h4.1, h5, h6, h7⟩

/--
If torsion fractions can take sufficiently separated values under
the form, graph samples can give good interpolation. Indeed after
applying `P`, one can set all but one of the coordinates independently
(and with size control); in place of that last coordinate read a
normalized version of the form.
-/
theorem exists_good_graph {R r U : ℝ} {P : GL B ℂ}
    (hr : r ≤ R) (hR : 1 ≤ R) (hb : log (Fintype.card B) ≤ R)
    (hell : 10 * R ≤ c.ℓ)
    (hP : GLBound R P)
    (hf : f ≠ 0) (hfr : ∀ i, ‖refHom (f i)‖ ≤ exp R)
    (x : Fin (c.D B) → B → ℤ) (hx : ∀ j i, ‖frac c.n (x j) i‖ ≤ exp r)
    (hsep : ∀ j k, j ≠ k → exp (R - U) ≤
      ‖(refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x j)) -
       (refHom ∘ f) ⬝ᵥ (P.val *ᵥ frac c.n (x k))‖) :
    ∃ l : Labels B c,
      (∀ s, ∃ j, l s = reduce c.n (x j)) ∧ (graph c f l).GridAligned P r U := by
  obtain ⟨i, T, hT, ht⟩ := reflection (postcomp_ne_zero refHom hf)
  let z j := P.val *ᵥ frac c.n (x j)
  let a j := (T.val *ᵥ z j) i
  let grid (s : Sample B c) (k : B) := a (s k)
  let v s := (T⁻¹).val *ᵥ grid s - z (s i)
  have hv (s) : (refHom ∘ f) ⬝ᵥ v s = 0 := by
    rw [ht]
    simp [v, mulVec_sub, grid, a]
  have hz j k : ‖z j k‖ ≤ exp (3 * R) :=
    (norm_dot_le_exp (hP.1 k) (hx j)).trans (Real.exp_le_exp.mpr (by linarith only [hr, hb]))
  have ha j : ‖a j‖ ≤ exp (4 * R) :=
    (norm_dot_le_exp (hT.1 i) (hz j)).trans (Real.exp_le_exp.mpr (by linarith only [hb]))
  let l (s : Sample B c) := reduce c.n (x (s i))
  obtain ⟨u, hu⟩ := graph_surj refHom l hf hv
  refine ⟨l, (fun s => ⟨s i, rfl⟩), u, (fun s => x (s i)), T * P, (fun _ => a),
    ?_, (fun _ => rfl), (fun s => hx (s i)), ?_, ?_, ?_, ?_⟩
  · intro s k
    rw [hu]
    have h : ‖((T⁻¹).val *ᵥ grid s) k‖ ≤ exp (5 * R) :=
      (norm_dot_le_exp (y := grid s) (hT.2 k) (fun i => ha _)).trans
        (Real.exp_le_exp.mpr (by linarith only [hb]))
    refine (norm_sub_le_exp h (hz _ _)).trans (Real.exp_le_exp.mpr ?_)
    rw [max_eq_left (by linarith only [hR])]
    linarith only [hR, hell]
  · constructor
    · exact (MatSmall.mul hT.1 hP.1).mono (by linarith only [hR, hb, hell])
    · rw [mul_inv_rev]
      exact (MatSmall.mul hP.2 hT.2).mono (by linarith only [hR, hb, hell])
  · intro s k
    rw [hu, Units.val_mul, ← mulVec_mulVec, P_sumPoint]
    change (T.val *ᵥ (v s + z (s i))) k = _
    simp [v, grid]
  · intro _ j
    exact (ha _).trans (Real.exp_le_exp.mpr (by linarith only [hR, hell]))
  · intro _ j k hj
    have h := hsep j k hj
    rw [ht, ht, ← mul_sub, norm_mul, norm_neg, sub_eq_add_neg R, Real.exp_add] at h
    exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (hfr i) (norm_nonneg _))) (Real.exp_pos _)

end OAI.NumberTheory.Transcendence.Mobile

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Machine
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

/-- Bundle the data constant through the proof. -/
structure Layout extends Config where
  B : Type
  J : Type
  [finB : Fintype B]
  [finJ : Fintype J]
  [decB : DecidableEq B]
  [decJ : DecidableEq J]
  [nonemptyJ : Nonempty J]
  valid : toConfig.Valid B
  cardJ : (Fintype.card J : ℝ) ≤ exp ℓ

namespace Layout

instance fieldb46p0 : OAI.projectionType (@finB) := @finB
instance fieldb46p1 : OAI.projectionType (@finJ) := @finJ
instance fieldb46p2 : OAI.projectionType (@decB) := @decB
instance fieldb46p3 : OAI.projectionType (@decJ) := @decJ
instance fieldb46p4 : OAI.projectionType (@nonemptyJ) := @nonemptyJ

variable (e : Layout)

instance : Nonempty e.B := Fintype.card_pos_iff.mp e.valid.b_pos

instance : NeZero e.n := by
  have hn : 0 < (e.n : ℝ) := (Real.exp_pos _).trans_le e.valid.n_ge
  exact ⟨by exact_mod_cast hn.ne'⟩

instance : Coe Layout Config := ⟨Layout.toConfig⟩

abbrev Z := ZMod e.n
abbrev SampleIdx := Sample e.B e
abbrev Memory := e.B ⊕ e.B
abbrev JointIdx := e.B ⊕ e.Memory
abbrev deg := e.D e.B
abbrev MonIdx := Mon e.JointIdx e.deg

/-- Range for one carry guess. -/
def carryRadius : ℤ := ⌈exp (5 * e.s : ℝ)⌉

abbrev Carry := ↥(Finset.Icc (-e.carryRadius) e.carryRadius)

abbrev Clock := Matrix e.B e.B e.Z

structure Slot where
  tag : e.SampleIdx
  u : e.B → e.Z
  S : e.Clock
  guess : Bool → e.B → e.Carry
deriving DecidableEq

abbrev Guess := Bool → e.B → e.Carry

def slotEquiv :
    e.Slot ≃ e.SampleIdx × (e.B → e.Z) × e.Clock × e.Guess where
  toFun s := (s.tag, s.u, s.S, s.guess)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

instance : Fintype e.Slot := Fintype.ofEquiv _ e.slotEquiv.symm

abbrev Sector := e.Slot × e.J
abbrev Full := e.Sector × e.MonIdx

/-- Parameters controlling our exact instructions. -/
structure Control (R : Type) where
  /-- coefficients for reads -/
  speed : Bool → e.B → e.Memory → R
  /-- writer matrix -/
  pen : Matrix e.B e.B R

/-- Input to the compilation. `move` is indexed by source vertex and path choice. -/
structure Machine (R : Type) where
  tagLabel : e.SampleIdx → e.B → e.Z
  handle : Bool → e.J → GL e.B e.Z
  r : e.B
  η : e.SampleIdx → e.B → R
  move : Bool → e.B → Matrix (e.J × e.MonIdx) (e.J × e.MonIdx) R
  ctl : e.Control R

/-- Elementary instruction. -/
inductive Inst
  | step (src : Bool) (a : e.B)
  | scan (phase : Bool) (a : e.B)
  | pulse (reverse : Bool)
  | write

variable {e} {R : Type}

@[simp] 
def Inst.src : e.Inst → Bool
  | .step v _ => v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

@[simp] 
def Inst.dst : e.Inst → Bool
  | .step v _ => !v
  | .scan .. => true
  | .pulse .. => false
  | .write => false

/-- Instruction lists are stored in product order (reversed execution order). -/
def scanList (phase : Bool) (a : e.B) : List e.Inst :=
  [.step true a, .scan phase a, .step false a]

variable (e)

/-- Each sweep is a composition of `scanList`s in an arbitrarily chosen order. -/
def sweepList (phase : Bool) : List e.Inst :=
  (Finset.univ : Finset e.B).toList.flatMap (scanList phase)

/-- Full program. -/
def recipe : List e.Inst :=
  [.write, .pulse true] ++ e.sweepList true ++
  [.pulse false] ++ e.sweepList false ++ [.write]

variable {e}

def signed {X : Type*} [Neg X] (b : Bool) (x : X) : X :=
  if b then -x else x

namespace Machine

variable (m : e.Machine R)

def position (v : Bool) (i : e.Sector) : e.B → e.Z :=
  (m.handle v i.2).val *ᵥ i.1.u

def pulseFn (b : Bool) (i : e.Sector) : e.Sector :=
  let g := (m.handle false i.2)⁻¹.val
  let x := m.tagLabel i.1.tag
  ({ i.1 with
     u := i.1.u + signed b (g *ᵥ x)
     S := i.1.S + signed b g }, i.2)

def pulsePerm (b : Bool) : Equiv.Perm e.Sector where
  toFun := m.pulseFn b
  invFun := m.pulseFn (!b)
  left_inv i := by cases b <;> simp [pulseFn, signed]
  right_inv i := by cases b <;> simp [pulseFn, signed]

end Machine

/-- Place a matrix on each sector, rerouted along a permutation. -/
def routed {S V U : Type} [DecidableEq S] [Zero R]
    (p : Equiv.Perm S) (A : S → Matrix V U R) : Matrix (S × V) (S × U) R :=
  Matrix.of fun i j => if i.1 = p j.1 then A j.1 i.2 j.2 else 0

/-- Replicate a matrix on the right pair of coordinates. -/
def copied {S I V U : Type} [DecidableEq S] [Zero R]
    (A : Matrix (I × V) (I × U) R) : Matrix ((S × I) × V) ((S × I) × U) R :=
  Matrix.of fun i j => if i.1.1 = j.1.1 then A (i.1.2, i.2) (j.1.2, j.2) else 0

variable [CommRing R]

/-- Joint monomial matrix of a register shift. -/
def shiftMat (b : e.B → R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg 1 (Sum.elim b 0)

/-- Joint monomial matrix of a memory translation linear in z plus constant. -/
def readMat (M : Matrix e.Memory e.B R) (b : e.Memory → R) :
    Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 0 M 1) (Sum.elim 0 b)

/-- Joint monomial matrix adding to z a linear function of y. -/
def writeMat (P : Matrix e.B e.B R) : Matrix e.MonIdx e.MonIdx R :=
  affMat e.deg (Matrix.fromBlocks 1 (Matrix.fromCols 0 P) 0 1) 0

namespace Machine

variable (m : e.Machine R)

/-- Coefficient matrix for a read. -/
def scanM (b : Bool) (a : e.B) : Matrix e.Memory e.B R :=
  Matrix.of fun i j => if j = m.r then m.ctl.speed b a i * e.n else 0

/-- Constant scalar for a read: lift minus n times guess. -/
def scanCarry (b : Bool) (a : e.B) (s : e.Sector) : R :=
  (m.position true s m.r).val - (e.n : R) * (s.1.guess b a).val

def scanMat (b : Bool) (a : e.B) (s : e.Sector) : Matrix e.MonIdx e.MonIdx R :=
  readMat (m.scanM b a) (m.scanCarry b a s • m.ctl.speed b a)

/-- Matrix implementing one instruction. -/
def op : e.Inst → Matrix e.Full e.Full R
  | .step v a => copied (m.move v a)
  | .scan b a => routed 1 (m.scanMat b a)
  | .pulse b => routed (m.pulsePerm b) fun s => shiftMat (signed b (m.η s.1.tag))
  | .write => routed 1 fun _ => writeMat m.ctl.pen

/-- Composite instruction. -/
def run (li : List e.Inst) : Matrix e.Full e.Full R :=
  (li.map m.op).prod

/-- Entire gate (joint indices). -/
def full : Matrix e.Full e.Full R := m.run e.recipe

end Machine

/-! ### Instantiation and polynomial presentation -/

variable (e)

abbrev WorldData := World e.B e e.J
abbrev SampleData := Samples e.B e

variable {e}

/-- Load a machine with a specialization of arithmetic world and samples. -/
def load (w : e.WorldData) (z : e.SampleData) (σ : qbar →+* R)
    (u : w.Param → R) (v : z.Param → R) (ctl : e.Control R) : e.Machine R where
  tagLabel := z.label
  handle := w.handle
  r := w.r
  η := z.atPlace σ v
  move := w.atPlace σ u
  ctl := ctl

section

variable (w : e.WorldData) (z : e.SampleData)

inductive Param where
  | move (a : w.Param)
  | sample (a : z.Param)
  | speed (b : Bool) (a : e.B) (i : e.Memory)
  | pen (i j : e.B)

/-- The polynomial version is obtained by taking `σ = C`, `t = X`. -/
def family (σ : qbar →+* R) (t : Param w z → R) : e.Machine R :=
  load w z σ (fun a => t (.move a)) (fun a => t (.sample a))
    ⟨fun b a i => t (.speed b a i), Matrix.of fun i j => t (.pen i j)⟩

def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X

end

/-! ### Some basic API -/

@[simp] lemma signed_false {X : Type*} [Neg X] (x : X) : signed false x = x := rfl
@[simp] lemma signed_true {X : Type*} [Neg X] (x : X) : signed true x = -x := rfl

lemma signed_add {X : Type*} [AddCommGroup X] (b) (x y : X) :
    signed b (x + y) = signed b x + signed b y := by
  cases b <;> simp [add_comm]

lemma signed_mulVec {I J : Type*} [Fintype J] (b : Bool)
    (A : Matrix I J R) (x : J → R) :
    signed b (A *ᵥ x) = A *ᵥ signed b x := by
  cases b <;> simp [mulVec_neg]

namespace Machine

section
omit [CommRing R]

variable (m : e.Machine R) (b : Bool) (i : e.Sector)

@[simp] lemma pulsePerm_tag : (m.pulsePerm b i).1.tag = i.1.tag := rfl
@[simp] lemma pulsePerm_guess : (m.pulsePerm b i).1.guess = i.1.guess := rfl
@[simp] lemma pulsePerm_j : (m.pulsePerm b i).2 = i.2 := rfl
lemma pulsePerm_u : (m.pulsePerm b i).1.u =
    i.1.u + signed b ((m.handle false i.2)⁻¹.val *ᵥ m.tagLabel i.1.tag) := rfl
lemma pulsePerm_S : (m.pulsePerm b i).1.S =
    i.1.S + signed b (m.handle false i.2)⁻¹.val := rfl

@[simp] lemma position_pulsePerm :
    m.position false (m.pulsePerm b i) = m.position false i + signed b (m.tagLabel i.1.tag) := by
  simp [position, pulsePerm_u, mulVec_add, signed_mulVec, mulVec_mulVec]

lemma pulsePerm_symm : (m.pulsePerm b).symm = m.pulsePerm (!b) := by
  ext j : 1
  rfl

lemma pulsePerm_cancel : m.pulsePerm true (m.pulsePerm false i) = i :=
  (m.pulsePerm false).symm_apply_apply i

end

variable (m : e.Machine R)

@[simp] lemma run_nil : m.run [] = 1 := rfl

lemma run_cons (a : e.Inst) (l : List e.Inst) : m.run (a :: l) = m.op a * m.run l := rfl

lemma run_append (l l' : List e.Inst) : m.run (l ++ l') = m.run l * m.run l' := by
  simp [run]

end Machine

inductive Walk : Bool → Bool → List e.Inst → Prop
  | nil (v : Bool) : Walk v v []
  | cons {v : Bool} {l : List e.Inst} (a : e.Inst) (h : Walk v a.src l) :
      Walk v a.dst (a :: l)

lemma Walk.append {v w z : Bool} {l l' : List e.Inst}
    (h : Walk w z l) (h' : Walk v w l') : Walk v z (l ++ l') := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact Walk.cons a ih

lemma walk_scanList (b : Bool) (i : e.B) : Walk false false (scanList b i) :=
  Walk.cons (.step true i) (Walk.cons (.scan b i) (Walk.cons (.step false i) (Walk.nil false)))

lemma walk_sweepList (b : Bool) : Walk false false (e.sweepList b) := by
  suffices ∀ l : List e.B, Walk false false (l.flatMap (scanList b)) from this _
  intro l
  induction l with
  | nil => exact Walk.nil _
  | cons i _ ih => exact (walk_scanList b i).append ih

lemma walk_recipe : Walk false false e.recipe := by
  unfold recipe
  refine Walk.append ?_ (Walk.cons .write (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList false)
  refine Walk.append ?_ (Walk.cons (.pulse false) (Walk.nil false))
  refine Walk.append ?_ (walk_sweepList true)
  exact Walk.cons .write (Walk.cons (.pulse true) (Walk.nil false))

lemma sweepList_length (b : Bool) :
    (e.sweepList b).length = Fintype.card e.B * 3 := by
  have h (l : List e.B) : (l.flatMap (scanList b)).length = l.length * 3 := by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      simp [scanList, Nat.add_mul, Nat.add_comm]
  simp only [sweepList, h, Finset.length_toList, Finset.card_univ]

lemma recipe_length : e.recipe.length = 6 * Fintype.card e.B + 4 := by
  simp only [recipe, List.length_append, List.length_cons, List.length_nil, sweepList_length]
  omega

end Layout
end OAI.NumberTheory.Transcendence.Mobile

end
end
end

-- OAI.NumberTheory.Transcendence.Mobile.Carry
section

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

section Saw
variable {n : ℕ}

/-- Short sawtooth (not necessarily a lift of `x`). -/
def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k

@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]

variable [NeZero n]

lemma abs_saw_mul_lt {k : ℕ} (hk : 0 < k) (x : ZMod n) :
    |saw k x| * k < (n : ℤ) := by
  rw [saw, abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))]
  apply (Int.ediv_mul_le _ (by positivity)).trans_lt
  exact_mod_cast ZMod.val_lt _

private def potential (t : ℤ) (x : ZMod n) : ℤ :=
  if 0 ≤ t then x.val else - (x.val : ℤ)

private lemma potential_est {x y : ZMod n} {t : ℤ} (h : y = x + t) :
    let charge := |t| + potential t x - potential t y
    (charge = 0 ∧ (y.val : ℤ) = x.val + t) ∨ (n : ℤ) ≤ charge := by
  have hx := x.val_lt
  have hy := y.val_lt
  intro charge
  have hdiv : (n : ℤ) ∣ charge := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold charge potential
    split
    · rw [abs_of_nonneg ‹_›]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
    · rw [abs_of_neg (by omega)]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
  rcases lt_trichotomy charge 0 with hc | hc | hc
  · have hle := Int.le_of_dvd (neg_pos.mpr hc) (dvd_neg.mpr hdiv)
    have := abs_nonneg t
    unfold charge potential at hle; split at hle <;> omega
  · left; refine ⟨hc, ?_⟩
    unfold charge potential at hc; split at hc
    · rw [abs_of_nonneg ‹_›] at hc; omega
    · rw [abs_of_neg (by omega)] at hc; omega
  · exact .inr (Int.le_of_dvd hc hdiv)

variable {I : Type*} [Fintype I]

/-- With exceptional fraction at most `δ`. -/
def Mostly (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ s : Finset I, (s.card : ℝ) ≤ δ * Fintype.card I ∧ ∀ i ∉ s, P i

lemma Mostly.imp {δ : ℝ} {P Q : I → Prop} (h : Mostly δ P) (hp : ∀ i, P i → Q i) :
    Mostly δ Q := by
  obtain ⟨s, hc, hm⟩ := h
  exact ⟨s, hc, fun i hi => hp i (hm i hi)⟩

lemma Mostly.mono {δ ε : ℝ} {P : I → Prop} (h : Mostly δ P) (hδε : δ ≤ ε) :
    Mostly ε P := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs.trans (by gcongr), hm⟩

lemma mostly_all {δ : ℝ} (hδ : 0 ≤ δ) {P : I → Prop} (h : ∀ i, P i) : Mostly δ P :=
  ⟨∅, by simp; positivity, fun i _ => h i⟩

lemma mostly_forall {J : Type*} [Fintype J] {δ : ℝ} {P : J → I → Prop}
    (h : ∀ j, Mostly δ (P j)) : Mostly (Fintype.card J * δ) (fun i => ∀ j, P j i) := by
  classical
  choose s hs hm using h
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun j _ => hs j))
    simp [mul_assoc]
  · exact fun i hi j => hm j i fun hj => hi (Finset.mem_biUnion.mpr ⟨j, by simp, hj⟩)

lemma mostly_val {δ : ℝ} (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly δ (fun i => ((x (p i)).val : ℤ) = (x i).val + t i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let bad i := ((x (p i)).val : ℤ) ≠ (x i).val + t i
  refine ⟨Finset.univ.filter bad, ?_, by simp [bad]⟩
  let w i : ℝ := potential (t i) (x i)
  have bound (i) : (if bad i then (1:ℝ) else 0) * n ≤
      δ * n + w i - w (p i) := by
    have aux : (if bad i then (1:ℤ) else 0) * n ≤
        |t i| + potential (t i) (x i) - potential (t (p i)) (x (p i)) := by
      rw [ht]
      rcases potential_est (hx i) with ⟨he, hg⟩|hle
      · rw [he, ite_eq_right (not_not.mpr hg), zero_mul]
      · apply le_trans _ hle; split <;> simp
    calc
      _ ≤ |(t i : ℝ)| + w i - w (p i) := by unfold w; exact_mod_cast aux
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hn).mp (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp p w, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_right h hn

lemma mostly_saw {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly (k * δ) (fun i => saw k (x (p i)) = saw k (x i) + t i) := by
  refine Mostly.imp (mostly_val p (fun i => (k : ZMod n) * x i) (fun i => k * t i)
    (by simp [hx, mul_add]) (by simp [ht]) ?_) ?_
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
  · intro i hi
    unfold saw
    rw [hi, Int.add_mul_ediv_left _ _ (by positivity)]

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix hiding mul_inv_rev
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

/-- Vector analogue of `MatSmall`. -/
def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r

namespace VecSmall

lemma mono {R : Type} [Norm R] {x : B → R}
    (hx : VecSmall r x) (hrs : r ≤ s) : VecSmall s x :=
  fun i => (hx i).trans (Real.exp_le_exp.mpr hrs)

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

lemma add (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x + y) :=
  fun i => norm_add_le_exp (hx i) (hy i)

lemma neg (hx : VecSmall r x) : VecSmall r (-x) :=
  fun i => by simpa using hx i

lemma sub (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma smul (hx : VecSmall r x) {a : K} (ha : ‖a‖ ≤ exp s) : VecSmall (s+r) (a • x) :=
  fun i => norm_mul_le_exp ha (hx i)

lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg

lemma mulVec {I : Type} [Fintype B] (hx : VecSmall r x) {M : Matrix I B K} (hM : MatSmall s M) :
    VecSmall (s + r + log (Fintype.card B)) (M *ᵥ x) := by
  intro i
  exact norm_sum_le_exp (fun j => norm_mul_le_exp (hM i j) (hx j))

end VecSmall

lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma mat (h : GLBound r g) : MatSmall r g.val := h.1

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

variable {K : Type} [NormedField K]

lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩

lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat

lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j

end GLBound

namespace Layout

lemma gsmul {R : Type} [CommRing R] [Fintype B] [DecidableEq B]
    (g : GL B R) (x : B → R) : g • x = g.val *ᵥ x := rfl

lemma smul_signed {G X : Type} [Group G] [AddGroup X] [DistribMulAction G X]
    (g : G) (b) (x : X) : g • signed b x = signed b (g • x) := by cases b <;> simp

end Layout

lemma VecSmall.gsmul {K : Type} [NormedField K] [Fintype B] [DecidableEq B] {x : B → K}
    (hx : VecSmall r x) {g : GL B K} (hg : GLBound s g) :
    VecSmall (s + r + log (Fintype.card B)) (g • x) :=
  hx.mulVec hg.mat

section Reduce
variable (n : ℕ) (x y : B → ℤ)

lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]
lemma reduce_neg : reduce n (-x) = - reduce n x := by ext; simp [reduce]
lemma reduce_sub : reduce n (x-y) = reduce n x - reduce n y := by ext; simp [reduce]
lemma reduce_zero : reduce n (0 : B → ℤ) = 0 := by ext; simp [reduce]

lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i

lemma frac_add : frac n (x+y) = frac n x + frac n y := by ext; simp [frac, add_div]
lemma frac_neg : frac n (-x) = - frac n x := by ext; simp [frac, neg_div]
lemma frac_sub : frac n (x-y) = frac n x - frac n y := by ext; simp [frac, sub_div]
lemma frac_zero : frac n (0 : B → ℤ) = 0 := by ext; simp [frac]

lemma frac_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    frac n (g • x) = glCast ℂ g • frac n x := by
  have e (t : B → ℤ) : frac n t = (n : ℂ)⁻¹ • (Int.castRingHom ℂ ∘ t) := by
    ext
    simp [frac, div_eq_inv_mul]
  rw [e, e, Layout.gsmul, Layout.gsmul, mulVec_smul]
  congr 1
  exact funext (RingHom.map_mulVec (Int.castRingHom ℂ) g.val x)

lemma norm_frac (i) : ‖frac n x i‖ = |(x i : ℝ)| / n := by simp [frac]

lemma cast_mul_frac [NeZero n] (i) : (n : ℂ) * frac n x i = x i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

open Layout

lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]

lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]

end Reduce

namespace Layout

variable {n : ℕ}

def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val

/-- Carry incurred in reducing an integral vector to its least nonnegative lift. -/
def excess (n : ℕ) (x : B → ℤ) (i : B) : ℤ :=
  (vals (reduce n x) i - x i) / n

variable [NeZero n]

@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

lemma vals_bound (x : B → ZMod n) : VecSmall 0 (frac n (vals x)) := by
  intro i
  rw [Real.exp_zero, norm_frac, div_le_one (by exact_mod_cast NeZero.pos n)]
  unfold vals
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (x i).val_lt.le

lemma excess_eq (x : B → ℤ) (i) :
    n * excess n x i = vals (reduce n x) i - x i := by
  unfold excess
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (reduce_vals (reduce n x)) i

lemma cast_excess (x : B → ℤ) (i) :
    (excess n x i : ℂ) = frac n (vals (reduce n x)) i - frac n x i := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from by exact_mod_cast NeZero.ne n)
  rw [mul_sub, cast_mul_frac, cast_mul_frac]
  exact_mod_cast excess_eq x i

lemma excess_bound {x : B → ℤ} (hx : VecSmall r (frac n x)) :
    VecSmall (max 0 r + 1) (excess n x) := by
  intro i
  change |((excess n x i : ℤ) : ℝ)| ≤ _
  rw [← Complex.norm_intCast, cast_excess]
  exact (vals_bound _).sub hx i

variable {e : Layout}

/-- Read formula relative to a chosen lift, phrased with the sum point. -/
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring

/-- Sum point in terms of the GL action. -/
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl

lemma sumPoint_action (w : e.WorldData) (v) (T : GL e.B ℤ) (z x) :
    SumPoint (w.P (!v)) e.n (w.action v T • z) (T • x) =
      glCast ℂ T • SumPoint (w.P v) e.n z x := by
  simp [sumPoint_def, World.action, mul_smul, frac_gsmul, smul_add]

abbrev Box (r : ℝ) := ↥(Finset.Icc (-⌈exp r⌉) ⌈exp r⌉)

def box {x : ℤ} (h : ‖x‖ ≤ exp r) : Box r :=
  ⟨x, Finset.mem_Icc.mpr (abs_le.mp (by
    have h' : |(x:ℝ)| ≤ (⌈exp r⌉ : ℤ) := h.trans (Int.le_ceil _)
    exact_mod_cast h'))⟩

lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma box_bound (hr : 0 ≤ r) (x : Box r) : ‖x.val‖ ≤ exp (r+1) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp x.property)
  change |(x.val : ℝ)| ≤ _
  apply le_trans (b := (⌈exp r⌉ : ℝ))
  · exact_mod_cast h
  · rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
    linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)

lemma carry_bound (x : e.Carry) : ‖x.val‖ ≤ exp (5 * e.s + 1) :=
  box_bound (by positivity) x

def mkCarry (e : Layout) {x : ℤ} (h : ‖x‖ ≤ exp (5 * e.s)) : e.Carry :=
  box h

instance : Nonempty e.Carry := ⟨mkCarry e (x := 0) (by rw [norm_zero]; positivity)⟩

set_option maxHeartbeats 600000 in
/-- A finite collection for expansion tags (frames, carries, guesses). -/

structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry

lemma Tile.ext {e : Layout} {r : ℝ} {u v : Tile e r} (h0 : @u.frame = @v.frame) (h1 : @u.carry = @v.carry) (h2 : @u.guess = @v.guess) : u = v := by
  cases u; cases v; congr

def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)

instance : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective

lemma card_tile (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _

end Layout

section SawVec
variable {n : ℕ}

/-- Vector of saws at log frequency `r`. -/
def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)

variable [NeZero n]

lemma sawVec_bound (r : ℝ) (x : B → ZMod n) :
    VecSmall (-r) (frac n (sawVec r x)) := by
  intro i
  rw [norm_frac, Real.exp_neg, div_le_iff₀ (by exact_mod_cast NeZero.pos n),
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
  exact_mod_cast (abs_saw_mul_lt (k := ⌈exp r⌉₊) (by positivity) (x i)).le

lemma mostly_sawVec [Fintype B] [Nonempty B] {I : Type*} [Fintype I] (hr : 0 ≤ r)
    (p : Equiv.Perm I) (x : I → B → ZMod n) (t : I → B → ℤ)
    (hx : ∀ i, x (p i) = x i + reduce n (t i)) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, VecSmall s (frac n (t i))) :
    Mostly (exp (log (Fintype.card B) + (r + 1 + s)))
      (fun i => sawVec r (x (p i)) = sawVec r (x i) + t i) := by
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_add]
  suffices ∀ j : B, Mostly (exp (r+1) * exp s)
      (fun i => sawVec r (x (p i)) j = sawVec r (x i) j + t i j) from
    (mostly_forall this).imp (fun _ h => funext h)
  intro j
  refine (mostly_saw (k := ⌈exp r⌉₊) (by positivity) p (fun i => x i j) (fun i => t i j)
    (fun i => congrFun (hx i) j) (by simp [ht])
    (δ := exp s) (fun i => by simpa only [norm_frac] using hb i j)).mono ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le, Real.one_le_exp hr]

end SawVec

end OAI.NumberTheory.Transcendence.Mobile

end
end
end
