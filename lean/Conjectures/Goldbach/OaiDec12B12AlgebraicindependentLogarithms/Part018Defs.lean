import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part000LogCard
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part017Valid
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Instructions

open MatrixApprox

section
variable {S : Type*} [Fintype S] [d : DecidableEq S]

/-- Position-dependent preliminary change of basis in the column hypothesis. -/
def flat (β : ℂ) (w : S → ℕ) (l : ℕ) : Coord S S ℂ where
  mat := Matrix.diagonal fun i => (Complex.exp β ^ l) ^ w i
  inv := Matrix.diagonal fun i => ((Complex.exp β ^ l) ^ w i)⁻¹
  mat_inv := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]
  inv_mat := by
    intro d'
    have hd : d' = d := Subsingleton.elim _ _
    subst d'
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h, Complex.exp_ne_zero]

end

variable {B : Probe.Board}

/-- Phase of one column read. -/
def colPhase (κ : (ZMod B.n)ˣ) (i : B.Island) (c : B.Col)
    (x : B.Arg i) (r : B.Reads i) : ℂ :=
  ZMod.stdAddChar
    (κ.val * ∑ a : B.Row, ∑ j : B.I i, ((x (a,c) j).val : ZMod B.n) * r (a,c) j)

/-- Family of column instructions in original coordinates, with types of auxiliary and spine
registers for analyzing the implementations over ℂ. -/
structure Columns (B : Probe.Board) where
  S : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [neS : Nonempty S]
  wt : S → ℕ
  raw : (i : B.Island) → B.Slot → B.Col → B.Arg i → Matrix S S qbar
  Aux : Type
  Spine : Type
  [finAux : Fintype Aux]
  [finSpine : Fintype Spine]
  [decAux : DecidableEq Aux]
  [decSpine : DecidableEq Spine]
  [neAux : Nonempty Aux]
  [neSpine : Nonempty Spine]

namespace Columns

instance fieldbexp18p0 : OAI.expProjectionType (@finS) := @finS
instance fieldbexp18p1 : OAI.expProjectionType (@decS) := @decS
instance fieldbexp18p2 : OAI.expProjectionType (@neS) := @neS
instance fieldbexp18p3 : OAI.expProjectionType (@finAux) := @finAux
instance fieldbexp18p4 : OAI.expProjectionType (@finSpine) := @finSpine
instance fieldbexp18p5 : OAI.expProjectionType (@decAux) := @decAux
instance fieldbexp18p6 : OAI.expProjectionType (@decSpine) := @decSpine
instance fieldbexp18p7 : OAI.expProjectionType (@neAux) := @neAux
instance fieldbexp18p8 : OAI.expProjectionType (@neSpine) := @neSpine

variable (C : Columns B)

abbrev Labels := B.Sig × C.Aux × C.Spine

abbrev Basis := Coord C.Labels C.S ℂ

/-- Gauge at exponent position `l`. -/
def gauge (β : ℂ) (G : C.Basis) (l : ℕ) : C.Basis :=
  G.comp (flat β C.wt l)

/-- Conjugate using the position-dependent gauge. -/
def express (β : ℂ) (G : C.Basis) (i : B.Island) (k : B.Slot)
    (A : Matrix C.S C.S ℂ) : Matrix C.Labels C.Labels ℂ :=
  let g := C.gauge β G (B.pos i k)
  g.change g A

def ideal (pad : B.Pad) (κ : (ZMod B.n)ˣ) (i : B.Island) (k : B.Slot)
    (c : B.Col) (x : B.Arg i) : Matrix C.Labels C.Labels ℂ :=
  Matrix.diagonal (fun z => colPhase κ i c x (B.reads pad i k z.1))

def rankBudget : ℝ := Fintype.card C.S / (B.b : ℝ)^600

/-- Approximate phase queries in a common coordinate system (up to position scaling). -/
def Reference (β : qbar) (D : ℝ) : Prop :=
  ∃ (pad : B.Pad) (κ : (ZMod B.n)ˣ) (G : C.Basis),
    B.Reference pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c x, Near C.rankBudget (-(D ^ (0.99 : ℝ)))
      (C.express β G i k ((C.raw i k c x).map (fun a => (a : ℂ))))
      (C.ideal pad κ i k c x)

/-- Saving hypothesis at a particular archimedean conjugation. -/
def Saving (β : qbar) (D : ℝ) (σ : GQ) : Prop :=
  σ β = β ∧
  (∀ i k c x, MatSmall (D / (B.b : ℝ)^600)
    ((C.raw i k c x).map (fun a => (σ a : ℂ)))) ∧
  ∃ (pad : B.Pad) (G : C.Basis),
    B.Masked pad ∧ G.Small (D / (B.b : ℝ)^600) ∧
    ∀ i k c, ∃ clean : B.Arg i → Matrix C.Labels C.Labels ℂ,
      Braid.Ported (fun _ => ()) (fun _ => B.reads pad i k) ((B.b : ℝ)^2000) clean ∧
      ∀ x, Near C.rankBudget (-((B.b : ℝ)^1000 * D))
        (C.express β G i k ((C.raw i k c x).map (fun a => (σ a : ℂ))))
        (clean x)

structure Valid (β : qbar) (wtMax : ℕ) (D : ℝ) : Prop where
  wt_le : ∀ j, C.wt j ≤ wtMax
  size : logCard C.S ≤ D ^ (0.00001 : ℝ)
  aux_size : logCard C.Aux ≤ B.r * (B.b : ℝ)^200
  height : ∀ i k c, Arith.affineHeight
    (fun z : B.Arg i × C.S × C.S => C.raw i k c z.1 z.2.1 z.2.2) ≤ D / (B.b : ℝ)^600
  reference : C.Reference β D
  saving : Arith.Often (1 / (B.s : ℝ)) (C.Saving β D)

end Columns

open Filter

/-- Intermediate target: arithmetic instructions cannot approximate phase queries
at the reference place while simultaneously being constrained by probe reads at
positive mass. Parameters are ordered: `s` large, all board data fixed, then
`D` (arithmetic height scale) large. -/
def NoColumn : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Probe.Board, s = B.s → B.Valid →
    ∀ (β : qbar) (wtMax : ℕ), ∀ᶠ D : ℝ in atTop, ∀ C : Columns B,
      ¬ C.Valid β wtMax D

end OAI.NumberTheory.Transcendence.Exponential.Instructions

end
end
end
