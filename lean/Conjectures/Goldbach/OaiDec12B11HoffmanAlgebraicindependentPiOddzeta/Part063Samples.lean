import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part056TorusInterpolation
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Compiler.Basic
section

/-!
# Polynomial sensor compiler: basic vocabulary

This directory is the elementary polynomial bridge to the sensor principle:
abstract versions/variants of paper 1 §L.4 (good operation) and §L.5
(terminal operation), shared across applications. This file does not
mention the arithmetic obstruction yet.

The state is split into *sectors* (labels, sheets, jet/mode indices,
etc.) and polynomial variables. We work backwards, since ideal actions
are polynomial substitutions, so we specify what an output evaluation
reads from the input. This agrees with `Tensor.Sensor.Gate`'s matrix
orientation. We say a row plays the row it reads.

Interpolation and terminal covers are tested on ordinary *point*
samples. This makes some packing issues invisible in the interface.
For example the terminal criterion will only ask that the points lie
on a union of few low-dimensional affine planes. A priori this may
seem too weak if the points are too scattered for packing cells;
our proof uses permanent idle copies and degeneration.

Logs in this directory are natural.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

/-! ## Samples -/

namespace Samples

/-- Can recover evaluation at any requested point via bounded weights.
The `card B * d` growth (rather than `d`) is convenient for Cartesian
interpolation. -/
def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p

/-- Cover samples by a bounded number of affine images.
`g` is a real upper bound on their number. -/
def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j

end Samples

/-! ## Terminal path expansions -/

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

/--
A finite sum of terms: an arbitrary matrix on sectors `S`, times a
polynomial kernel indexed by `V` (output) and `U` (input). The kernel
depends only on a point `W` attached to each sector. Sector matrix is
block-diagonal along the fibers of `W`.

A tag can for instance record paths and carries. `U` and `V` include
both polynomial state indices and memory indices.
-/
structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

instance fieldb261p0 : OAI.projectionType (@Expansion.finiteTag) := @Expansion.finiteTag

def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)

def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d

/-! ## Good behavior -/

open Classical in
/-- One sector-row plays another. -/
def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0

def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)

/-- Evaluation row on a product of monomial bases. -/
def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y

/-- Exponents include all monomials up to this degree. -/
def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m

def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d

/--
A gate in sector `i` subtracts `w` from the first memory slot and
swaps the second memory slot with the polynomial state.
-/
def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))

end Expansion

/-! ## Quantitative compiler parameters -/

/--
Fixed for the obstruction. **Not** the actual gate ports.
* `B`: base point variables read from each sector.
* `H`: other state-polynomial variables, to be exchanged.
* `k`: per-coordinate grid size for the ideal target.
* `I`: idle index for the ideal target, indexing disjoint
  interpolation blocks.
* `Λ`: controls dimension slack, read/terminal deficit and
  constants in the price obstruction; chosen before `k`.
* `L`: format log-allowance also paying for the catalyst; can be
  chosen with knowledge of all other parameters.

Natural logs. All inequalities needed for validity are listed
below.
-/
structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ

instance fieldb261p1 : OAI.projectionType (@Setup.finB) := @Setup.finB
instance fieldb261p2 : OAI.projectionType (@Setup.finH) := @Setup.finH
instance fieldb261p3 : OAI.projectionType (@Setup.finI) := @Setup.finI

namespace Setup

variable (s : Setup)

def b := Fintype.card s.B
def h := Fintype.card s.H

structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L

/-- Safety factor. -/
def R : ℝ := s.Λ ^ 10

/-- Precision multiplier in the obstruction's arithmetic step. -/
def cost : ℝ := s.R ^ 100

/-- Absolute budget for rank corrections in the obstruction. -/
def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))

/-- Required sample/interpolation and input degree. -/
def degree : ℕ := 4 * (s.b + s.h) * s.k

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

/-- Sufficient terminal hypotheses for a path expansion. `Y`, `Y'`
are slope indices besides sector `S`; `M`, `M'` are memory indices.
No bound on entries of the main kernel or sector matrices is needed. -/
structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W

/-- Good action hypotheses. Sectors used in the witness are laid out in
a product (`I` × samples) injected into the available sector type.
`q` measures extraction cost (one can inflate `q` at will if enough
precision is available). -/
structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  y' : Y' → s.H →₀ ℕ
  m' : M' → s.B ⊕ s.H →₀ ℕ
  y : Y → s.H →₀ ℕ
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  J : Type
  [finJ : Fintype J]
  pick : s.I × J → S
  inj : Function.Injective pick
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q

instance fieldb261p4 : OAI.projectionType (@Demonstration.finJ) := @Demonstration.finJ

def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Recipe.Defs
section

/-!
# Fixed recipes

Commands for elementary stations and memory shifts/dilations.
Requirement for the fixed recipe implementing the good action at
any sector where read and write decoding succeed.

The commands are listed **in matrix execution order** (command zero
first, then command one multiplied on the left). Hence evaluation
runs backward: when using a polynomial substitution viewpoint, the
*last* command's action on points is applied *first*.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

inductive Cmd (M R W : Type)
  | read (j : M) (r : R)
  | write (j : M) (w : W)
  | shift (j : M)
  | scale (j : M)

namespace Cmd

variable {M R W H : Type} {K : Type*}

/-- The two commands with an actual probe. -/
def Station : Cmd M R W → Prop
  | .read .. => True
  | .write .. => True
  | _ => False

open Classical in
/-- The action (in evaluation coordinates). -/
def act [Semiring K] (cmd : Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : K)
    (y : H → K) (m : M → K) : (H → K) × (M → K) :=
  match cmd with
  | .read j t =>
      (y, fun i => if i = j then m i + a * r t y else m i)
  | .write j t =>
      (fun h => y h + (a * m j) * w t h, m)
  | .shift j =>
      (y, fun i => if i = j then m i + a else m i)
  | .scale j =>
      (y, fun i => if i = j then a * m i else m i)

/-- Run the commands backward. -/
def exec [Semiring K] (c : ℕ → Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : ℕ → K) :
    ℕ → (H → K) → (M → K) → (H → K) × (M → K)
  | 0, y, m => (y, m)
  | n+1, y, m =>
      let z := (c n).act r w (a n) y m
      exec c r w a n z.1 z.2

end Cmd

section Decode

variable {B H R W : Type} [Fintype R] [Fintype W]

/-- Row `j` of the left multiplier and shift decode coordinate `j`. -/
def DecodesRead (L : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (r : R → (H → ℂ) → ℂ) (z : B → ℂ) : Prop :=
  ∀ y, L *ᵥ (fun i => r i y) + d = Sum.elim z y

open Classical in
/-- Write vectors linearly span the whole state-variable space. -/
def DecodesWrite (L : Matrix H W ℂ) (w : W → H → ℂ) : Prop :=
  ∀ j h, ∑ i, L j i * w i h = if h = j then 1 else 0

/--
A program works if its non-station parameters (for shift and scale)
can be chosen based on just the *decoders*, independently of the
sector's coordinates and probes. Station commands will be used with
scalar `1`. No constraint on probes in sectors that fail decoding.
-/
def Programmable (c : ℕ → Cmd (B ⊕ H) R W) (len : ℕ) : Prop :=
  ∀ (Lr : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (Lw : Matrix H W ℂ) (E : ℝ), 1 ≤ E →
    (∀ i j, ‖Lr i j‖ ≤ E) →
    (∀ i, ‖d i‖ ≤ E) →
    (∀ i j, ‖Lw i j‖ ≤ E) →
    ∃ a : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 2 * E) ∧
      (∀ n, (c n).Station → a n = 1) ∧
      ∀ r w z, DecodesRead Lr d r z → DecodesWrite Lw w →
      ∀ y x t, Cmd.exec c r w a len y (Sum.elim x t) =
        (t, Sum.elim (x - z) y)

end Decode

/-- Short fixed program. -/
structure Recipe (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] where
  len : ℕ
  cmds : ℕ → Cmd (B ⊕ H) R W
  short : len ≤
    100 * (Fintype.card B + Fintype.card H) * (Fintype.card R + Fintype.card W + 1)
  works : Programmable cmds len

/-- Every nonempty-base shape admits a recipe. -/
class HasRecipes : Prop where
  make (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] :
    Nonempty B → Nonempty (Recipe B H R W)

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Actions
section

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker
open MumfordTate.L (msteps)

variable {S B U V T : Type}

/-! ## Moves and play -/

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem one [DecidableEq (S × V)] (i : S) (x : V → R) :
    Plays 1 i x i x := by
  classical
  intro k u
  by_cases e : i = k <;>
    simp [Matrix.one_apply, e]

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, ite_false] using h k u

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) R} {k : S} {z : T → R}
    (h : Plays A i x j y) (g : Plays D j y k z) :
    Plays (A * D) i x k z := by
  classical
  intro l t
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using g l t

/-- The block transition on a sector suffices. -/
theorem of_block (M : Matrix V U R)
    (diag : ∀ v u, A (i,v) (j,u) = M v u)
    (zero : ∀ k, j ≠ k → ∀ v u, A (i,v) (k,u) = 0)
    (act : x ᵥ* M = y) :
    Plays A i x j y := by
  intro k u
  split_ifs with h
  · subst k
    simp only [diag]
    exact congrFun act u
  · simp only [zero k h, mul_zero, Finset.sum_const_zero]

/-- Pull through an embedding of this sector block into a larger gate. -/
theorem lift {S' : Type} (h : Plays A i x j y)
    (f : S → S') (hf : Function.Injective f)
    {C : Matrix (S' × V) (S' × U) R}
    (diag : ∀ k v u, C (f i,v) (f k,u) = A (i,v) (k,u))
    (zero : ∀ k ∉ Set.range f, ∀ v u, C (f i,v) (k,u) = 0) :
    Plays C (f i) x (f j) y := by
  intro k u
  by_cases hk : k ∈ Set.range f
  · obtain ⟨k, rfl⟩ := hk
    classical
    simp only [diag, h.coeff]
    split_ifs <;> grind
  · have : f j ≠ k := fun h => hk ⟨j, h⟩
    simp only [zero k hk, mul_zero, Finset.sum_const_zero, ite_eq_right this]

theorem kron [DecidableEq S] (i : S) (M : Matrix V U R) (act : x ᵥ* M = y) :
    Plays ((1 : Matrix S S R) ⊗ₖ M) i x i y :=
  of_block M (by simp [Matrix.kroneckerMap_apply])
    (by intro k h; simp [Matrix.kroneckerMap_apply, h]) act

end Plays

section Chain

variable [Fintype S]
  {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (S × X 0)]

theorem plays_msteps_cmd
    {K : Type} [Semiring K] {H M R W : Type}
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) K}
    {c : ℕ → Cmd M R W} {r : R → (H → K) → K} {w : W → H → K}
    {a : ℕ → K} {n : ℕ} {s : S}
    {e : ∀ i, (H → K) × (M → K) → X i → K}
    (h : ∀ i < n, ∀ y m, Plays (A i) s (e (i+1) (y,m)) s
      (e i ((c i).act r w (a i) y m))) (y m) :
    Plays (msteps (V := fun i => S × X i) A n)
      s (e n (y,m)) s (e 0 (Cmd.exec c r w a n y m)) := by
  induction n generalizing y m with
  | zero =>
    rw [msteps, Cmd.exec]
    exact Plays.one _ _
  | succ n ih =>
    rw [msteps, Cmd.exec]
    exact (h n (Nat.lt_succ_self n) y m).mul
      (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)) _ _)

end Chain

section Reads

variable [Fintype S]
  {Y M : ℕ → Type} [∀ i, Fintype (Y i)] [∀ i, Fintype (M i)]
  [DecidableEq (S × Y 0 × M 0)]

theorem reads_msteps_cmd
    {H R W : Type}
    {A : ∀ i, Matrix (S × Y (i+1) × M (i+1)) (S × Y i × M i) ℂ}
    {c : ℕ → Cmd (B ⊕ H) R W} {r : R → (H → ℂ) → ℂ} {w : W → H → ℂ}
    {a : ℕ → ℂ} {n : ℕ} {s : S} {z : B → ℂ}
    {b : ∀ i, Y i → H →₀ ℕ} {d : ∀ i, M i → B ⊕ H →₀ ℕ}
    (h : ∀ i < n, ∀ y m,
      let p := (c i).act r w (a i) y m
      Plays (A i) s (ev₂ (b (i+1)) (d (i+1)) y m) s (ev₂ (b i) (d i) p.1 p.2))
    (act : ∀ y x t, Cmd.exec c r w a n y (Sum.elim x t) =
      (t, Sum.elim (x - z) y)) :
    Reads (msteps (V := fun i => S × Y i × M i) A n)
      (b n) (d n) (b 0) (d 0) s z := by
  intro y x t
  have := plays_msteps_cmd (X := fun i => Y i × M i) (c := c) (r := r) (w := w)
    (a := a) (e := fun i p => ev₂ (b i) (d i) p.1 p.2) h y (Sum.elim x t)
  rw [act] at this
  exact this

end Reads

/-! ## Monomial exponents -/

section Poly

variable {σ τ : Type} {n d : ℕ}
open PolyAction

theorem Spans.mono {a : U → σ →₀ ℕ} (h : Spans d a) (le : n ≤ d) :
    Spans n a := fun m hm => h m (hm.trans le)

theorem Spans.mon (le : n ≤ d) : Spans n (Mon.val (σ := σ) (d := d)) :=
  fun m hm => ⟨⟨m, hm.trans le⟩, rfl⟩

theorem BoundedDeg.mono {a : U → σ →₀ ℕ} (h : BoundedDeg d a) (le : d ≤ n) :
    BoundedDeg n a := fun i => (h i).trans le

theorem BoundedDeg.mon (le : d ≤ n) : BoundedDeg n (Mon.val (σ := σ) (d := d)) :=
  fun i => i.le.trans le

theorem ev₂_mon {K : Type} [CommMonoid K] (y : σ → K) (m : τ → K)
    (i : Mon σ n × Mon τ d) :
    ev₂ Mon.val Mon.val y m i = evalVec n y i.1 * evalVec d m i.2 := rfl

end Poly

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-- The kernel part of `Expansion`. -/
structure Kernel (B V U : Type) where
  Tag : Type
  [finTag : Fintype Tag]
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

instance fieldb264p0 : OAI.projectionType (@Kernel.finTag) := @Kernel.finTag

/-- A matrix admits expansion with the specified kernel and points. -/
def Expands (W : S → B → ℂ) (K : Kernel B V U)
    (A : Matrix (S × V) (S × U) ℂ) : Prop :=
  ∃ aux : K.Tag → Matrix S S ℂ,
    (∀ t i j, aux t i j ≠ 0 → W i = W j) ∧
    ∀ i j v u, A (i,v) (j,u) =
      ∑ t, aux t i j * MvPolynomial.eval (W i) (K.ker t v u)

variable {W : S → B → ℂ} {K : Kernel B V U}

def Expansion.kernel (E : Expansion W V U) : Kernel B V U :=
  ⟨E.Tag, E.ker⟩

theorem Expansion.expands (E : Expansion W V U) :
    Expands W E.kernel E.mat :=
  ⟨E.aux, E.respect, fun _ _ _ _ => rfl⟩

namespace Kernel

def LowDeg (K : Kernel B V U) (d : ℕ) : Prop :=
  ∀ t v u, (K.ker t v u).totalDegree ≤ d

def size (K : Kernel B V U) : ℕ := Fintype.card K.Tag

theorem LowDeg.mono {n m : ℕ} (h : K.LowDeg n) (le : n ≤ m) : K.LowDeg m :=
  fun t v u => (h t v u).trans le

def mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) : Kernel B V T where
  Tag := K.Tag × L.Tag
  ker t := K.ker t.1 * L.ker t.2

@[simp] theorem size_mul [Fintype U] (K : Kernel B V U) (L : Kernel B U T) :
    (K.mul L).size = K.size * L.size :=
  Fintype.card_prod _ _

theorem LowDeg.mul [Fintype U] {L : Kernel B U T} {m n : ℕ}
    (h : K.LowDeg m) (g : L.LowDeg n) :
    (K.mul L).LowDeg (m+n) := by
  rintro ⟨t, s⟩ v u
  change ((K.ker t * L.ker s) v u).totalDegree ≤ m+n
  rw [Matrix.mul_apply]
  refine (MvPolynomial.totalDegree_finsetSum ..).trans (Finset.sup_le ?_)
  exact fun i _ => (MvPolynomial.totalDegree_mul ..).trans
    (Nat.add_le_add (h t v i) (g s i u))

def single (p : Matrix V U (MvPolynomial B ℂ)) : Kernel B V U where
  Tag := Unit
  ker _ := p

@[simp] theorem size_single (p : Matrix V U (MvPolynomial B ℂ)) :
    (single p).size = 1 := Fintype.card_unit

def constant (B : Type) (M : Matrix V U ℂ) : Kernel B V U :=
  single (M.map MvPolynomial.C)

@[simp] theorem size_constant (B : Type) (M : Matrix V U ℂ) :
    (constant B M).size = 1 := size_single _

theorem constant_lowDeg (B : Type) (M : Matrix V U ℂ) :
    (constant B M).LowDeg 0 := by
  intro _ i j
  exact le_of_eq (MvPolynomial.totalDegree_C _)

end Kernel

namespace Expands
variable {A : Matrix (S × V) (S × U) ℂ}

theorem expansion (h : Expands W K A) :
    ∃ E : Expansion W V U, E.mat = A ∧ E.kernel = K := by
  obtain ⟨aux, h, g⟩ := h
  refine ⟨⟨_,aux,h,K.ker⟩, ?_, rfl⟩
  ext ⟨i, v⟩ ⟨j, u⟩
  exact (g i j v u).symm

theorem mul [Fintype S] [Fintype U]
    {D : Matrix (S × U) (S × T) ℂ} {L : Kernel B U T}
    (h : Expands W K A) (g : Expands W L D) :
    Expands W (K.mul L) (A * D) := by
  obtain ⟨a, ra, ha⟩ := h
  obtain ⟨d, rd, hd⟩ := g
  refine ⟨fun t => a t.1 * d t.2, ?_, ?_⟩
  · rintro ⟨t, s⟩ i j h
    change (a t * d s) i j ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ra t i l (left_ne_zero_of_mul h)).trans
      (rd s l j (right_ne_zero_of_mul h))
  intro i j v u
  change _ = ∑ t : K.Tag × L.Tag, (a t.1 * d t.2) i j *
    MvPolynomial.eval (W i) ((K.ker t.1 * L.ker t.2) v u)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [ha, hd, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul_sum]
  -- left: l y t s; right: (t,s) l y. swap l, y through (t,s)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun s _ => ?_))
  by_cases e : a t i l = 0
  · simp only [e, zero_mul]
  · rw [← ra t i l e]
    ring

theorem single (p : Matrix V U (MvPolynomial B ℂ)) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j)
    (eq : ∀ i j v u, A (i, v) (j, u) = a i j * MvPolynomial.eval (W i) (p v u)) :
    Expands W (Kernel.single p) A := by
  refine ⟨fun _ => a, fun _ => ha, fun i j v u => ?_⟩
  rw [eq]
  change _ = ∑ _ : Unit, a i j * MvPolynomial.eval (W i) (p v u)
  simp

theorem kron (M : Matrix V U ℂ) (a : Matrix S S ℂ)
    (ha : ∀ i j, a i j ≠ 0 → W i = W j) :
    Expands W (Kernel.constant B M) (a ⊗ₖ M) :=
  single _ a ha (by simp [Matrix.kroneckerMap_apply])

theorem one [DecidableEq V] [DecidableEq (S × V)] :
    Expands W (Kernel.constant B (1 : Matrix V V ℂ)) 1 := by
  classical
  apply single _ (1 : Matrix S S ℂ)
  · simp +contextual [Matrix.one_apply]
  intro i j v u
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

end Expands

section Family

variable {X : Type} [Fintype X] {F : X → Kernel B V U}

/-- Pay for a finite menu of kernels in the alphabet size. -/
def Kernel.union (F : X → Kernel B V U) : Kernel B V U where
  Tag := Σ x, (F x).Tag
  ker t := (F t.1).ker t.2

theorem Kernel.size_union (F : X → Kernel B V U) :
    (union F).size = ∑ x, (F x).size := Fintype.card_sigma

theorem Kernel.lowDeg_union {d : ℕ} (h : ∀ x, (F x).LowDeg d) :
    (Kernel.union F).LowDeg d := fun t => h t.1 t.2

theorem Expands.sum {A : X → Matrix (S × V) (S × U) ℂ}
    (h : ∀ x, Expands W (F x) (A x)) :
    Expands W (Kernel.union F) (∑ x, A x) := by
  choose a ha he using h
  refine ⟨fun t => a t.1 t.2, fun t => ha t.1 t.2, fun i j v u => ?_⟩
  change _ = ∑ t : Σ x, (F x).Tag, a t.1 t.2 i j *
    MvPolynomial.eval (W i) ((F t.1).ker t.2 v u)
  simp only [Fintype.sum_sigma, Matrix.sum_apply, he]

theorem Expands.zero : Expands W K 0 :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem Expands.union {x : X} {A : Matrix (S × V) (S × U) ℂ}
    (h : Expands W (F x) A) :
    Expands W (Kernel.union F) A := by
  classical
  have g (y : X) : Expands W (F y) (if x = y then A else 0) := by
    split
    · subst y; exact h
    · exact .zero
  simpa using Expands.sum g

end Family

/-! ## Kernel chains -/

section Chain

variable {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]

def Kernel.chain (f : ∀ i, Kernel B (X (i+1)) (X i)) : ∀ n, Kernel B (X n) (X 0)
  | 0 => Kernel.constant B 1
  | n+1 => (f n).mul (chain f n)

variable {f : ∀ i, Kernel B (X (i+1)) (X i)}

theorem Kernel.chain_lowDeg {d n : ℕ} (h : ∀ i < n, (f i).LowDeg d) :
    (chain f n).LowDeg (n * d) := by
  induction n with
  | zero => rw [chain, zero_mul]; exact constant_lowDeg _ _
  | succ n ih =>
    rw [chain, Nat.succ_mul, Nat.add_comm (n * d)]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

theorem Kernel.size_chain (f : ∀ i, Kernel B (X (i+1)) (X i)) (n : ℕ) :
    (chain f n).size = ∏ i ∈ Finset.range n, (f i).size := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, size_mul, ih, Finset.prod_range_succ, Nat.mul_comm]

theorem Kernel.size_chain_le {n : ℕ} {h : ℝ} (g : ∀ i < n, ((f i).size : ℝ) ≤ Real.exp h) :
    ((chain f n).size : ℝ) ≤ Real.exp (n * h) := by
  rw [size_chain, Nat.cast_prod, Real.exp_nat_mul]
  exact le_trans (Finset.prod_le_prod₀ (by intros; positivity)
    (fun i hi => g i (Finset.mem_range.mp hi))) (by simp)

theorem expands_msteps [Fintype S] [DecidableEq (S × X 0)]
    {A : ∀ i, Matrix (S × X (i+1)) (S × X i) ℂ} {n : ℕ}
    (h : ∀ i < n, Expands W (f i) (A i)) :
    Expands W (Kernel.chain f n) (msteps (V := fun i => S × X i) A n) := by
  induction n with
  | zero => rw [Kernel.chain, msteps]; exact .one
  | succ n ih =>
    rw [Kernel.chain, msteps]
    exact (h n (Nat.lt_succ_self n)).mul (ih fun i hi => h i (Nat.lt_succ_of_lt hi))

end Chain

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Packing
section

/-!
# Packing many gates

A direct sum of gates (along the state wire) and a tensor product
of gates (e.g., multiple slots for the F argument). Used to transport
the compiler criteria and arithmetic hypotheses.

`warp` is the common operation of acting in the state variables only.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MatrixApprox
open scoped Kronecker

variable {K X B W : Type}

/-! ## State warps -/

section Warp
variable {A C A' C' : Type} [Fintype A] [Fintype C] [Semiring K]

/-- Multiply on left and right on the state wire only. -/
def warp (L : Matrix C' C K) (R : Matrix A A' K)
    (T : Matrix (C × B) (A × W) K) :
    Matrix (C' × B) (A' × W) K :=
  Matrix.of fun cb aw =>
    ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1

variable (L : Matrix C' C K) (R : Matrix A A' K)
  (T : Matrix (C × B) (A × W) K)

theorem warp_apply (cb aw) :
    warp L R T cb aw =
      ∑ i, ∑ j, L cb.1 i * T (i,cb.2) (j,aw.2) * R j aw.1 := rfl

theorem warp_eq_kron [Fintype B] [Fintype W] [DecidableEq B] [DecidableEq W] :
    warp L R T =
      (L ⊗ₖ (1 : Matrix B B K)) * T * (R ⊗ₖ (1 : Matrix W W K)) := by
  ext ⟨c,b⟩ ⟨a,w⟩
  rw [Matrix.mul_assoc]
  simp [warp_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [Finset.mul_sum, mul_assoc]

theorem map_warp {K' : Type} [Semiring K'] (f : K →+* K') :
    (warp L R T).map f = warp (L.map f) (R.map f) (T.map f) := by
  ext
  simp [warp_apply]

/-- Memory-fixed block. -/
def cut (b : B) (w : W) {U V : Type}
    (T : Matrix (U × B) (V × W) K) : Matrix U V K :=
  T.submatrix (fun i => (i,b)) (fun j => (j,w))

theorem cut_warp (b : B) (w : W) :
    cut b w (warp L R T) = L * cut b w T * R := by
  ext
  rw [Matrix.mul_assoc]
  simp only [cut, Matrix.submatrix_apply, warp_apply, Matrix.mul_apply, Finset.mul_sum,
    mul_assoc]

omit [Semiring K] [Fintype A] [Fintype C] in
theorem eq_of_cut_eq {T U : Matrix (C × B) (A × W) K}
    (h : ∀ b w, cut b w T = cut b w U) : T = U := by
  ext ⟨i,b⟩ ⟨j,w⟩
  exact congrFun (congrFun (h b w) i) j

theorem warp_one [DecidableEq A] [DecidableEq C] :
    warp 1 1 T = T :=
  eq_of_cut_eq (by simp [cut_warp])

theorem warp_warp {A'' C'' : Type} [Fintype A'] [Fintype C']
    (L' : Matrix C'' C' K) (R' : Matrix A' A'' K) :
    warp L' R' (warp L R T) = warp (L' * L) (R * R') T :=
  eq_of_cut_eq (by simp only [cut_warp, Matrix.mul_assoc, implies_true])

theorem warp_pick [DecidableEq A] [DecidableEq C]
    (f : C' → C) (g : A' → A) :
    warp (Matrix.of fun i j => if f i = j then 1 else 0)
      (Matrix.of fun i j => if i = g j then 1 else 0) T =
      T.submatrix (Prod.map f id) (Prod.map g id) := by
  ext cb aw
  simp [warp_apply, ite_mul, mul_ite, Prod.map]

end Warp

/-! ## Stacking -/

section Stack
variable {A C : Type}

def stackEquiv (X C B : Type) : (X × C) × B ≃ (C × B) × X :=
  (Equiv.prodAssoc ..).trans (Equiv.prodComm ..)

variable [DecidableEq X]

/-- Stack along the state indices. -/
def stack [Zero K] (T : X → Matrix (C × B) (A × W) K) :
    Matrix ((X × C) × B) ((X × A) × W) K :=
  (Matrix.blockDiagonal T).submatrix (stackEquiv ..) (stackEquiv ..)

theorem stack_apply [Zero K] (T : X → Matrix (C × B) (A × W) K)
    (cb aw) :
    stack T cb aw = if cb.1.1 = aw.1.1 then
      T cb.1.1 (cb.1.2, cb.2) (aw.1.2, aw.2) else 0 :=
  Matrix.blockDiagonal_apply T _ _

theorem map_stack {K' : Type} [Zero K] [Zero K'] (f : K → K') (hf : f 0 = 0)
    (T : X → Matrix (C × B) (A × W) K) :
    (stack T).map f = stack (fun x => (T x).map f) := by
  ext cb aw
  simp only [Matrix.map_apply, stack_apply]
  split
  · rfl
  · exact hf

/-- Stack just one wire. -/
def stackWire [Zero K] (L : X → Matrix C A K) : Matrix (X × C) (X × A) K :=
  (Matrix.blockDiagonal L).submatrix (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem stackWire_apply [Zero K] (L : X → Matrix C A K) (xc ya) :
    stackWire L xc ya = if xc.1 = ya.1 then L xc.1 xc.2 ya.2 else 0 :=
  Matrix.blockDiagonal_apply L _ _

theorem cut_stack [Zero K] (b : B) (w : W) (T : X → Matrix (C × B) (A × W) K) :
    cut b w (stack T) = stackWire (fun x => cut b w (T x)) := by
  ext xc ya
  simp only [cut, Matrix.submatrix_apply, stack_apply, stackWire_apply]

variable [Semiring K] [Fintype X] {A' C' : Type}

theorem stackWire_mul [Fintype C] (L : X → Matrix C' C K) (D : X → Matrix C A K) :
    stackWire (fun x => L x * D x) = stackWire L * stackWire D := by
  simp only [stackWire, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_mul {U : Type} [Fintype C] [Fintype B]
    (L : X → Matrix (C' × U) (C × B) K) (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => L x * T x) = stack L * stack T := by
  simp only [stack, Matrix.blockDiagonal_mul, Matrix.submatrix_mul_equiv]

theorem stack_warp [Fintype C] [Fintype A]
    (L : X → Matrix C' C K) (R : X → Matrix A A' K)
    (T : X → Matrix (C × B) (A × W) K) :
    stack (fun x => warp (L x) (R x) (T x)) =
      warp (stackWire L) (stackWire R) (stack T) :=
  eq_of_cut_eq (by simp only [cut_stack, cut_warp, stackWire_mul, implies_true])

end Stack

/-! ## Tensor products on slots -/

section Slots
variable {S : Type} [Fintype S] {A C M N : S → Type}

/-- Tensor product, organizing all states before all memories. -/
def parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((∀ i, C i) × (∀ i, N i)) ((∀ i, A i) × (∀ i, M i)) K :=
  (piKronecker T).submatrix (Equiv.arrowProdEquivProdArrow ..).symm
    (Equiv.arrowProdEquivProdArrow ..).symm

theorem parallel_apply [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (cb aw) :
    parallel T cb aw = ∏ i, T i (cb.1 i, cb.2 i) (aw.1 i, aw.2 i) := rfl

theorem cut_parallel [CommMonoid K] (T : ∀ i, Matrix (C i × N i) (A i × M i) K)
    (b : ∀ i, N i) (w : ∀ i, M i) :
    cut b w (parallel T) = piKronecker (fun i => cut (b i) (w i) (T i)) := rfl

variable [DecidableEq X]

/-- Stack many parallel gates with common port formats. -/
def mount [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    Matrix ((X × (∀ i, C i)) × (∀ i, N i))
      ((X × (∀ i, A i)) × (∀ i, M i)) K :=
  stack (fun x => parallel (T x))

theorem mount_apply [CommMonoidWithZero K]
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) (cb aw) :
    mount T cb aw = if cb.1.1 = aw.1.1 then
      ∏ i, T cb.1.1 i (cb.1.2 i, cb.2 i) (aw.1.2 i, aw.2 i) else 0 :=
  stack_apply _ _ _

theorem map_mount {K' : Type} [CommSemiring K] [CommSemiring K'] (f : K →+* K')
    (T : X → ∀ i, Matrix (C i × N i) (A i × M i) K) :
    (mount T).map f = mount (fun x i => (T x i).map f) := by
  ext cb aw
  simp [mount_apply, apply_ite f]

end Slots

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Spec
section

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

abbrev lost (G : Game l cost) (t r : ℝ) (M : Matrix (C × B) (A × W) K) : Prop :=
  G.defeated (p := ⟨A,W,C,B⟩) t r M

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

theorem warp (h : G.lost t r M) (L : Matrix C' C K) (R : Matrix A A' K) :
    G.lost t r (Compiler.warp L R M) := by
  classical
  rw [Compiler.warp_eq_kron]
  exact transform h _ _ _ _

theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]

theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr

theorem map (h : G.lost t r M) {K' : Type} [Field K'] [CharZero K']
    (φ : K →+* K') : G.lost t r (M.map φ) :=
  defeated.map h φ

theorem rank_add_move (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.rank_add_move h hx hr

theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr

end lost
end Tensor.Sensor.Game

namespace Compiler

open MumfordTate.L (layout)

structure Strategy (s : Setup) extends Game s.L s.cost where
  terminal {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ}
    {E : Expansion W (Y' × M') (Y × M)} {t r : ℝ} :
    s.Terminal E → t ≤ 1 → r ≤ s.budget →
      toGame.lost t r (layout E.mat)
  good {S Y M Y' M' : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {q r : ℝ} :
    s.Demonstration A q →
      Near r (-s.threshold q) N (layout A) →
        ¬ toGame.lost 0 r N

class Principle : Prop where
  strategy (s : Setup) : s.Valid → Nonempty (Strategy s)

theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
    {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
    (h : Expands W K A)
    (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
    (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
    (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
    (hc : Samples.Covered d g W) (hd : d ≤ s.b)
    (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
    (ht : t ≤ 1) (hr : r ≤ s.budget) :
    G.lost t r (layout A) := by
  obtain ⟨E, rfl, rfl⟩ := h.expansion
  exact G.terminal ⟨hs, hy, hy', ⟨n, hn, hk⟩, ha, ⟨d, hd, g, hg, hc⟩⟩ ht hr

/-! ## Orientation helper -/

def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose

theorem Expands.transpose {S D V U : Type} {W : S → D → ℂ}
    {A : Matrix (S × V) (S × U) ℂ} {K : Kernel D V U}
    (h : Expands W K A) : Expands W K.transpose A.transpose := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun t => (a t).transpose, fun t i j n => (ha t j i n).symm, fun i j u v => ?_⟩
  change A (j,v) (i,u) = ∑ t, a t j i * MvPolynomial.eval (W i) (K.ker t v u)
  rw [he]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : a t j i = 0
  · simp only [e, zero_mul]
  · rw [ha t j i e]

theorem Kernel.LowDeg.transpose {D V U : Type} {K : Kernel D V U} {n : ℕ}
    (h : K.LowDeg n) : K.transpose.LowDeg n :=
  fun t u v => h t v u

@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl

end Compiler
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Thin
section

/-!
# Thin sample sets

An interface on point samples packaging coverage by affine subspaces. The
power saving signals that the *total* cost of degree-k interpolation on all
the planes will be much smaller than ambient interpolation cost.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler.Samples

variable {T S I : Type} [Fintype T]

def Thin (a : ℝ) (k : ℕ) (W : S → T → ℂ) : Prop :=
  ∃ d ≤ Fintype.card T, Covered d ((k : ℝ) ^ ((Fintype.card T : ℝ) - d - a⁻¹)) W

variable {a b : ℝ} {k : ℕ} {W : S → T → ℂ}

lemma Thin.mono (h : Thin a k W) (hk : 1 ≤ k) (ha : 0 < a) (hab : a ≤ b) : Thin b k W := by
  obtain ⟨d, hd, G, f, hG, hw⟩ := h
  exact ⟨d, hd, G, f, hG.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (sub_le_sub_left ((inv_le_inv₀ (ha.trans_le hab) ha).mpr hab) _)), hw⟩

lemma Thin.comp (h : Thin a k W) (j : I → S) : Thin a k (W ∘ j) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  exact ⟨d, hd, G, f, hG, M, c, fun i => hw (j i)⟩

lemma Thin.reindex (h : Thin a k W) {T' : Type} [Fintype T'] (e : T ≃ T') :
    Thin a k (fun i => W i ∘ e.symm) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  rw [Thin, ← Fintype.card_congr e]
  refine ⟨d, hd, G, f, hG, fun g => (M g).submatrix e.symm id,
    fun g => c g ∘ e.symm, fun i => ?_⟩
  obtain ⟨g, z, eq⟩ := hw i
  exact ⟨g, z, congrArg (fun f : T → ℂ => f ∘ e.symm) eq⟩

end OAI.NumberTheory.Transcendence.Compiler.Samples

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde
section

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

/-- Affine Vandermonde, rectangular with arbitrary row labels. -/
def vander (n : ℕ) (z : ι → R) : Matrix ι (Fin n) R :=
  .of fun i j => z i ^ (j : ℕ)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

end Vander

theorem vander_eq_rectVandermonde [CommRing R] (n : ℕ) (z : ι → R) :
    vander n z = rectVandermonde z 1 n := by
  ext; simp [vander_apply, rectVandermonde_apply]

theorem vander_eq_vandermonde [CommRing R] (z : Fin n → R) :
    vander n z = vandermonde z := rfl

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

open Classical in
/-- Lagrange interpolation matrix. -/
def lagrange (n : ℕ) (z : ι → K) : Matrix (Fin n) ι K :=
  .of fun j i => (Lagrange.basis univ z i).coeff j

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)

theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]

theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i

def vanderCoord (hc : Fintype.card ι = n) (hz : Function.Injective z) :
    Coord ι (Fin n) K where
  mat := vander n z
  inv := lagrange n z
  mat_inv := vander_mul_lagrange_of_le hc.le hz
  inv_mat := lagrange_mul_vander_of_le hc.ge hz

end Interp

theorem vandermonde_inv_eq_lagrange [Field K] {z : Fin n → K}
    (hz : Function.Injective z) : (vandermonde z)⁻¹ = lagrange n z :=
  inv_eq_right_inv (vander_mul_lagrange_of_le (Fintype.card_fin n).le hz)

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub

private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this

private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k

theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _

theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _

open Real (exp)

theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply prod_le_prod₀
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)

end Abv

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

theorem small_vander (hh : 0 ≤ h) (hv : ∀ i, ‖z i‖ ≤ exp h) :
    MatSmall (n * h) (vander n z) := by
  intro i j
  rw [vander_apply, norm_pow, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) (hv i) _).trans
    (pow_le_pow_right₀ (Real.one_le_exp hh) j.isLt.le)

/-- Bounds on both the nodes and their separation. -/
structure Tame (h : ℝ) (z : ι → K) : Prop where
  nonneg : 0 ≤ h
  norm_le (i : ι) : ‖z i‖ ≤ exp h
  sep (i i' : ι) : i ≠ i' → exp (-h) ≤ ‖z i - z i'‖

theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this

theorem Tame.mono (hz : Tame h z) {h' : ℝ} (le : h ≤ h') : Tame h' z where
  nonneg := hz.nonneg.trans le
  norm_le i := (hz.norm_le i).trans (Real.exp_le_exp.mpr le)
  sep i j hij := (Real.exp_le_exp.mpr (neg_le_neg le)).trans (hz.sep i j hij)

theorem Tame.small_vander (hz : Tame h z) :
    MatSmall (n * h) (vander n z) :=
  Grid.small_vander hz.nonneg hz.norm_le

variable [Fintype ι]

theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]

theorem Tame.small_coord (hz : Tame h z) (hc : Fintype.card ι = n) :
    (vanderCoord hc hz.injective).Small (n * (2 * h + 1)) := by
  subst n
  refine ⟨fun i j => (hz.small_vander i j).trans (Real.exp_le_exp.mpr ?_), hz.small_lagrange⟩
  exact mul_le_mul_of_nonneg_left (by linarith [hz.nonneg]) (by positivity)

theorem small_vandermonde_inv {z : Fin n → K} (hz : Tame h z) :
    MatSmall (n * (2 * h + 1)) (vandermonde z)⁻¹ := by
  rw [vandermonde_inv_eq_lagrange hz.injective]
  exact (hz.small_coord (Fintype.card_fin n)).2

end Norm

end OAI.NumberTheory.Transcendence.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.Grid.Mv
section

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

/-- Turn a vector of bounded exponents into a multiexponent. -/
def toExp {n : ℕ} (e : B → Fin n) : B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun b => (e b).val)

theorem toExp_apply {n : ℕ} (e : B → Fin n) (b : B) : toExp e b = (e b).val := rfl

theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)

section
variable [Field K]

open Classical in
/-- Fundamental polynomials for interpolation on the grid. -/
def mvL (z : B → ι → K) (i : B → ι) : MvPolynomial B K :=
  ∑ e : B → Fin (Fintype.card ι), monomial (toExp e) (∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b))

variable (z : B → ι → K) (i : B → ι)

theorem coeff_toExp_mvL (e : B → Fin (Fintype.card ι)) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange (Fintype.card ι) (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin (Fintype.card ι), toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < (Fintype.card ι) := by
  have hn : 0 < (Fintype.card ι) := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * ((Fintype.card ι) - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin (Fintype.card ι), x b ^ j.val * lagrange (Fintype.card ι) (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin (Fintype.card ι), z b (j b) ^ k.val * lagrange (Fintype.card ι) (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander (Fintype.card ι) (z b) * lagrange (Fintype.card ι) (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Interpolation formula on a box grid. -/
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < (Fintype.card ι)) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * (Fintype.card ι * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..

end OAI.NumberTheory.Transcendence.Grid

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Samples
section

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}

theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

theorem sum_norm_eval_mvL [DecidableEq B] (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    ∑ i : B → ι, ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+3) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => norm_eval_mvL hz ht hx i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, Nat.cast_pow]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

end Grid

namespace Compiler.Samples

/-! ## Resolution calculus -/

variable {A B S T : Type}

/-- Recover evaluation at a single point x. -/
def Recovers [Fintype S] (d : ℕ) (h : ℝ) (W : S → B → ℂ) (x : B → ℂ) : Prop :=
  ∃ a : S → ℂ,
    (∑ i, ‖a i‖) ≤ exp h ∧
    ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
      eval x p = ∑ i, a i * eval (W i) p

section

variable {W : S → B → ℂ} {x : B → ℂ} {d : ℕ} {h h' : ℝ} [Fintype S] [Fintype T]

theorem Recovers.mono {d' : ℕ} (r : Recovers d h W x) (hd : d' ≤ d) (hh : h ≤ h') :
    Recovers d' h' W x := by
  obtain ⟨a, ha, he⟩ := r
  exact ⟨a, ha.trans (Real.exp_le_exp.mpr hh), fun p hp => he p (hp.trans hd)⟩

theorem Recovers.trans {V : T → B → ℂ}
    (r : Recovers d h W x) (s : ∀ i, Recovers d h' V (W i)) :
    Recovers d (h+h') V x := by
  obtain ⟨a, ha, he⟩ := r
  choose b hb hf using s
  refine ⟨fun j => ∑ i, a i * b i j, ?_, ?_⟩
  · rw [Real.exp_add]
    refine (Finset.sum_le_sum (fun j _ => norm_sum_le _ _)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg h'))
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)
  · intro p hp
    rw [he p hp]
    simp_rw [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hf i p hp]
    simp only [Finset.mul_sum, mul_assoc]

theorem Recovers.point (i : S) : Recovers d 0 W (W i) := by
  classical
  refine ⟨fun j => if i = j then 1 else 0, ?_, ?_⟩
  · simp [apply_ite norm]
  · simp

variable [Fintype B]

theorem Resolves.recovers (r : Resolves d h W) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ b, ‖x b‖ ≤ exp t) :
    Recovers d (h + card B * (d : ℝ) * t) W x :=
  r _ ht x hx

theorem Resolves.mono (r : Resolves d h W) (hh : h ≤ h') : Resolves d h' W :=
  fun _ ht _ hx => (r.recovers ht hx).mono le_rfl (by gcongr)

theorem Resolves.of_comp (f : T → S) (r : Resolves d h (W ∘ f)) : Resolves d h W := by
  intro t ht x hx
  exact ((r.recovers ht hx).trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)

omit [Fintype B] in
theorem Recovers.map (r : Recovers d h W x)
    (f : (B → ℂ) → (A → ℂ)) (g : A → MvPolynomial B ℂ)
    (hd : ∀ i, (g i).totalDegree ≤ 1)
    (hf : ∀ z i, eval z (g i) = f z i) :
    Recovers d h (f ∘ W) (f x) := by
  obtain ⟨a, ha, he⟩ := r
  refine ⟨a, ha, fun p hp => ?_⟩
  have e (z) : eval z (bind₁ g p) = eval (f z) p := by
    calc
      _ = eval (fun i => eval z (g i)) p := eval₂Hom_bind₁ ..
      _ = _ := by rw [show (fun i => eval z (g i)) = f z from funext (hf z)]
  rw [← e, he _ ((totalDegree_bind₁_le hd p).trans (by simpa using hp))]
  simp only [e, Function.comp_apply]

theorem Resolves.reindex [Fintype A] (r : Resolves d h W) (e : B ≃ A) :
    Resolves d h (fun i => W i ∘ e.symm) := by
  intro t ht z hz
  have s := (r.recovers (x := z ∘ e) ht (fun b => hz _)).map
    (fun q => q ∘ e.symm) (fun i => X (e.symm i))
    (by simp) (by simp)
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
    Fintype.card_congr e] at s
  exact s

theorem Recovers.affine (r : Recovers d h W x) (M : Matrix A B ℂ) (c : A → ℂ) :
    Recovers d h (fun i => M *ᵥ W i + c) (M *ᵥ x + c) :=
  Recovers.map r (fun z => M *ᵥ z + c) (PolyAction.affine M c)
    (PolyAction.totalDegree_affine_le M c) (PolyAction.eval_affine M c)

omit [Fintype B] in
theorem Recovers.of_comp (f : T → S) (r : Recovers d h (W ∘ f) x) : Recovers d h W x :=
  (r.trans (fun j => Recovers.point (f j))).mono le_rfl (by simp)

/-- Triangular joining. Samples in the second set of coordinates
may depend arbitrarily on the first index. -/
theorem Resolves.prod [Fintype A] {V : S → T → A → ℂ}
    (r : Resolves d h W) (s : ∀ i, Resolves d h' (V i)) :
    Resolves d (h+h') (fun i : S × T => Sum.elim (W i.1) (V i.1 i.2)) := by
  intro t ht z hz
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hz' : Sum.elim x y = z := funext (by rintro (_|_) <;> rfl)
  have r' := (r.recovers (x := x) ht (fun b => hz _)).map (fun p => Sum.elim p y)
    (Sum.elim X (fun a => C (y a))) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)
  rw [hz'] at r'
  rw [Fintype.card_sum, Nat.cast_add]
  rw [show h+h' + ((card B : ℝ) + card A) * d * t =
    (h + card B * (d : ℝ) * t) + (h' + card A * (d : ℝ) * t) by ring]
  refine r'.trans (fun i => Recovers.of_comp (Prod.mk i) ?_)
  exact ((s i).recovers (x := y) ht (fun a => hz _)).map (Sum.elim (W i))
    (Sum.elim (fun b => C (W i b)) X) (by rintro (_|_) <;> simp)
    (by rintro _ (_|_) <;> simp)

theorem Resolves.inv_of_affine [DecidableEq B] {M : Matrix B B ℂ} {c : B → ℂ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hd : 1 ≤ d) :
    ∃ N : Matrix B B ℂ, N * M = 1 := by
  have lift (x : B → ℂ) : ∃ y, M *ᵥ y = x := by
    have hx (b) : ‖(x+c) b‖ ≤ exp ‖x+c‖ :=
      (norm_le_pi_norm (x+c) b).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    obtain ⟨a, -, he⟩ := r _ (norm_nonneg _) _ hx
    refine ⟨∑ i, a i • W i, ?_⟩
    rw [Matrix.mulVec_sum]
    ext b
    have hp : (X b - C (c b)).totalDegree ≤ d :=
      (totalDegree_sub ..).trans (by simpa using hd)
    simpa [Matrix.mulVec_smul] using (he _ hp).symm
  let Id : Matrix B B ℂ := 1
  choose y hy using (fun b => lift (fun i => Id i b))
  refine ⟨Matrix.of (fun i b => y b i), mul_eq_one_comm.mpr ?_⟩
  ext i b
  exact congrFun (hy b) i

/-- Change coordinates to a resolving set. No inverse norm needed, or
even a separate invertibility proof. -/
theorem Resolves.of_affine (M : Matrix B B ℂ) (c : B → ℂ) {u : ℝ}
    (r : Resolves d h (fun i => M *ᵥ W i + c)) (hu : 0 ≤ u)
    (hM : ∀ i j, ‖M i j‖ ≤ exp u) (hc : ∀ i, ‖c i‖ ≤ exp u) :
    Resolves d (h + card B * (d : ℝ) * (u + card B)) W := by
  classical
  intro t ht z hz
  have norm (b : B) : ‖(M *ᵥ z + c) b‖ ≤ exp (u+t+card B) := by
    have hs : ‖(M *ᵥ z) b‖ ≤ card B * exp (u+t) := by
      change ‖∑ j, M b j * z j‖ ≤ _
      have hj (j) : ‖M b j * z j‖ ≤ exp (u+t) := by
        rw [norm_mul, Real.exp_add]
        exact mul_le_mul (hM b j) (hz j) (norm_nonneg _) (Real.exp_nonneg _)
      simpa using norm_sum_le_of_le Finset.univ (fun j _ => hj j)
    have hc' := (hc b).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right ht))
    refine (norm_add_le _ _).trans ((add_le_add hs hc').trans ?_)
    rw [Real.exp_add (u+t), mul_comm (exp (u+t))]
    simpa [add_mul] using mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (card B : ℝ)) (Real.exp_nonneg (u+t))
  have rr := r.recovers (by positivity) norm
  rw [show h + card B * (d : ℝ) * (u + card B) + card B * (d : ℝ) * t =
    h + card B * (d : ℝ) * (u+t+card B) by ring]
  by_cases hd : d = 0
  · obtain ⟨a, ha, he⟩ := rr
    refine ⟨a, ha, fun p hp => ?_⟩
    have g := he p hp
    rw [totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)] at g ⊢
    simpa only [eval_C] using g
  · obtain ⟨N, hN⟩ := r.inv_of_affine (by omega)
    have g := rr.affine N (-(N *ᵥ c))
    simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hN, Matrix.one_mulVec, add_neg_cancel_right] at g
    exact g

end

/-! ## Grids -/

open Grid

theorem resolves_grid [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι]
    {z : B → ι → ℂ} {h : ℝ} (hz : ∀ b, Tame h (z b)) {d : ℕ} (hd : d < card ι) :
    Resolves d (card B * (((d : ℝ)+1) * (2*h+3))) (fun i : B → ι => fun b => z b (i b)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show card (Fin (d+1)) ≤ card ι by rw [Fintype.card_fin]; exact hd)
  let u (b) := z b ∘ e
  have hu (b) : Tame h (u b) :=
    ⟨(hz b).nonneg, fun i => (hz b).norm_le (e i),
      fun i j ne => (hz b).sep (e i) (e j) (e.injective.ne ne)⟩
  apply Resolves.of_comp (fun i : B → Fin (d+1) => e ∘ i)
  intro t ht x hx
  refine ⟨fun i => eval x (mvL u i), ?_, ?_⟩
  · have g := sum_norm_eval_mvL hu ht hx
    rw [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      mul_add (card B : ℝ), ← mul_assoc _ (d : ℝ)] at g
    exact g
  · intro p hp
    have deg (b : B) : degreeOf b p < card (Fin (d+1)) := by
      rw [Fintype.card_fin]
      exact ((degreeOf_le_totalDegree p b).trans hp).trans_lt (Nat.lt_succ_self d)
    rw [← eval_mvL_interp (fun b => (hu b).injective) deg x]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end Compiler.Samples

namespace Grid

theorem exists_uniform_tame {K ι B : Type*} [NormedField K] [Finite ι] [Finite B]
    {z : B → ι → K} (hz : ∀ b, Function.Injective (z b)) :
    ∃ h : ℝ, ∀ b, Tame h (z b) := by
  obtain ⟨u, hu⟩ := (Set.finite_range (fun i : B × ι => ‖z i.1 i.2‖)).bddAbove
  obtain ⟨v, hv⟩ := (Set.finite_range
    (fun i : B × ι × ι => -Real.log ‖z i.1 i.2.1 - z i.1 i.2.2‖)).bddAbove
  refine ⟨max 0 (max u v), fun b => ⟨le_max_left _ _, fun i => ?_, fun i j hij => ?_⟩⟩
  · refine le_trans ?_ (Real.add_one_le_exp _)
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact ((hu ⟨(b,i), rfl⟩).trans (le_max_left u v)).trans (le_max_right ..)
  · rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr
      (sub_ne_zero.mpr ((hz b).ne hij))), neg_le]
    exact ((hv ⟨(b,i,j), rfl⟩).trans (le_max_right u v)).trans (le_max_right ..)

theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt

theorem tame_natCast (n : ℕ) : Tame n (fun i : Fin n => (i.val : ℂ)) where
  nonneg := by positivity
  norm_le i := by
    rw [Complex.norm_natCast]
    exact (Nat.cast_le.mpr i.isLt.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  sep i j h := (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
    (norm_natCast_sub_ge_one _ _ (mt Fin.ext h))

/-- Unit grid in [0,1]. -/
def unitPoint (n : ℕ) (i : Fin n) : ℂ := (i.val : ℂ) / n

theorem unitPoint_norm {n : ℕ} (i : Fin n) : ‖unitPoint n i‖ ≤ 1 := by
  rw [unitPoint, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr i.isLt.le) (by positivity)

theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Grid

namespace Compiler.Samples
open Grid

variable {A B S T : Type}

/-- Lowering degree also lowers the allowed growth exponent at infinity;
re-interpolate on a unit grid. -/
theorem Resolves.lower [Fintype B] [Fintype S] {W : S → B → ℂ} {d D : ℕ} {h : ℝ}
    (r : Resolves D h W) (hd : d ≤ D) :
    Resolves d (h + card B * (((d : ℝ)+1) * (2*(d+1 : ℝ)+3))) W := by
  classical
  have rg := resolves_grid (B := B) (fun _ => unitPoint_tame (d+1))
    (d := d) (by simp)
  rw [Nat.cast_add, Nat.cast_one] at rg
  intro t ht x hx
  refine ((rg.recovers ht hx).trans (h' := h) (fun i => ?_)).mono le_rfl (by linarith)
  exact (r.recovers (x := fun b => unitPoint (d+1) (i b)) (t := 0) le_rfl
    (fun b => by rw [Real.exp_zero]; exact unitPoint_norm _)).mono hd (by simp)

/-! ## Covers -/

private theorem submodule_param [Fintype B] (V : Submodule ℂ (B → ℂ)) (d : ℕ)
    (h : Module.finrank ℂ V ≤ d) :
    ∃ M : Matrix B (Fin d) ℂ, ∀ x ∈ V, ∃ y, M *ᵥ y = x := by
  let e := (Module.finBasis ℂ V).equivFun
  let p : (Fin d → ℂ) →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  refine ⟨LinearMap.toMatrix' (V.subtype.comp (e.symm.toLinearMap.comp p)), ?_⟩
  intro x hx
  let y := Function.extend (Fin.castLE h) (e ⟨x,hx⟩) (fun _ => 0)
  refine ⟨y, ?_⟩
  have py : p y = e ⟨x,hx⟩ := funext fun i =>
    (Fin.castLE_injective h).extend_apply (e ⟨x,hx⟩) (fun _ => 0) i
  rw [LinearMap.toMatrix'_mulVec]
  change (e.symm (p y) : B → ℂ) = x
  rw [py, e.symm_apply_apply]

variable {G : Type} {W : S → B → ℂ} {d : ℕ} {g : ℝ}

/-- Cover by translates of low-dimensional submodules. -/
theorem covered_of_submodules [Fintype B] [Fintype G]
    (V : G → Submodule ℂ (B → ℂ)) (c : G → B → ℂ)
    (h : ∀ j, Module.finrank ℂ (V j) ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j, W i - c j ∈ V j) :
    Covered d g W := by
  choose M hM using (fun j => submodule_param (V j) d (h j))
  refine ⟨G, inferInstance, count, M, c, fun i => ?_⟩
  obtain ⟨j, hj⟩ := cover i
  obtain ⟨y, hy⟩ := hM j _ hj
  exact ⟨j, y, (sub_eq_iff_eq_add.mp hy.symm)⟩

theorem covered_of_rank [Fintype B] [Fintype G] [Fintype A]
    (M : G → Matrix B A ℂ) (c : G → B → ℂ)
    (h : ∀ j, (M j).rank ≤ d) (count : (card G : ℝ) ≤ g)
    (cover : ∀ i, ∃ j x, W i = M j *ᵥ x + c j) :
    Covered d g W := by
  apply covered_of_submodules (fun j => (M j).mulVecLin.range) c h count
  intro i
  obtain ⟨j, x, hx⟩ := cover i
  exact ⟨j, x, (sub_eq_iff_eq_add.mpr hx).symm⟩

theorem Covered.mono [Fintype B] (r : Covered d g W) {d' : ℕ} {g' : ℝ}
    (hd : d ≤ d') (hg : g ≤ g') :
    Covered d' g' W := by
  obtain ⟨G, f, count, M, c, cover⟩ := r
  refine covered_of_rank M c (fun j => ?_) (count.trans hg) cover
  exact le_trans (by simpa using Matrix.rank_le_card_width (M j)) hd

theorem Covered.comp (r : Covered d g W) (f : T → S) :
    Covered d g (W ∘ f) := by
  obtain ⟨G, fin, count, M, c, cover⟩ := r
  exact ⟨G, fin, count, M, c, fun i => cover (f i)⟩

theorem covered_of_hyperplanes [Fintype B]
    (f : B → ℂ) (hf : f ≠ 0) (vals : Finset ℂ) (count : (vals.card : ℝ) ≤ g)
    (cover : ∀ i, f ⬝ᵥ W i ∈ vals) :
    Covered (card B - 1) g W := by
  classical
  let L := dotProductBilin ℂ ℂ f
  have surj : Function.Surjective L := by
    intro x
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hf
    refine ⟨Pi.single i (x / f i), ?_⟩
    change f ⬝ᵥ _ = x
    rw [dotProduct_single, mul_div_cancel₀]
    exact hi
  choose c hc using surj
  refine covered_of_submodules (fun _ : vals => L.ker) (fun x => c x) (fun _ => ?_)
    (by simpa using count) (fun i => ⟨⟨L (W i), cover i⟩, ?_⟩)
  · have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (show Function.Surjective L from fun x => ⟨c x, hc x⟩), finrank_top, Module.finrank_self,
      Module.finrank_pi] at h
    omega
  · change L (W i - c (L (W i))) = 0
    rw [map_sub, hc, sub_self]

end Compiler.Samples
end OAI.NumberTheory.Transcendence

end
end
end
