import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part034Game
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part045Exact
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Mathlib.NumberTheory.Padics.PadicNumbers
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part004Defs
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part016Basic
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

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
section

/-!
# Interface between geometry and gates

As in the circuit argument of P4, transport of positional periods gives two
simultaneous types of identities: complex (at scale) and finite (torsion).
Here we formulate just what is needed of those identities and their
Galois covariance to implement column instruction gates. This variant
takes a fixed integral excitation vector in carrier coordinates. It works
on ordinary monomials in the affine loop, using integral matrix
transport on the carrier (no rational idempotent needed at this stage).

In `NoLift`, `Seed` is the complex part (including the scale data), and
`Activates`, `Reference` and `Saves` are the finite part.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift

open Probe Drive PolyAction Arith Filter
open scoped Matrix

/-- Carrier data. The board fields `s,n,m,U,r,c` are not used in this type's
fields (changing them preserves the field types definitionally). -/
structure Seed (B : Board) where
  F : IntermediateField ℚ ℂ
  K : IntermediateField ℚ ℂ
  [nfF : NumberField F]
  [nfK : NumberField K]
  α : Scale
  β : qbar
  ι : Type
  [dec : DecidableEq ι]
  [fin : Fintype ι]
  V : Vertex F ι
  d : ℕ
  x : ι → ℤ
  M : (i : B.Island) → B.I i → Matrix (B.I i) (Mon ι d) ℤ
  ev : B.W → ℂ
  u : (i : B.Island) → B.Slot → B.I i → Mon ι d → ℂ
  β_mem : (β : ℂ) ∈ K
  decks : ∃ c ≤ B.b, V.HasDecks False 1 c
  card_ι : Nat.card ι ≤ B.b
  card_Mon : Nat.card (Mon ι d) ≤ B.b
  d_le : d ≤ B.b
  x_le (t) : (x t).natAbs ≤ B.b
  M_le (i j a m) : |(M i j a m : ℝ)| ≤ Real.exp B.b
  ev_indep : LinearIndependent ℚ ev
  u_light (i k j m) :
    ∃ v, α.Light v ∧ α.Rep v (u i k j m) ∧ ∀ᶠ r in α.ultra, v r ∈ K
  law (i k j) :
    (α.ι (Complex.exp β)) ^ B.pos i k •
        (u i k j ᵥ* affMat d (V.P.val.map α.ι) 0) =
      (ev ᵥ* (B.T i k).map (Int.castRingHom ℂ)) ᵥ* (M i j).map (Int.castRingHom ℂ)

namespace Seed
instance fieldbexp26p0 : OAI.expProjectionType (@dec) := @dec
instance fieldbexp26p1 : OAI.expProjectionType (@fin) := @fin
instance fieldbexp26p2 : OAI.expProjectionType (@nfF) := @nfF
instance fieldbexp26p3 : OAI.expProjectionType (@nfK) := @nfK

variable {B : Board} (S : Seed B)

/-- Projecting the excitation column to coordinate `j` recovers a multiple,
by a common unit, of the corresponding basis vector. -/
def Activates {n : ℕ} (κ : (ZMod n)ˣ) : Prop :=
  ∀ i j, (S.M i j).map (Int.castRingHom (ZMod n)) *ᵥ
      evalVec S.d (fun t => (S.x t : ZMod n)) =
    Pi.single j (κ : ZMod n)

/-- Galois covariance of two pad directions. -/
def Rel {n : ℕ} [NeZero n] (σ : GK S.F) (τ : (ZMod n)ˣ) (i : B.Island)
    (a a' : B.I i → ZMod n) : Prop :=
  ∀ j,
    (a ᵥ* (S.M i j).map (Int.castRingHom (ZMod n))) ᵥ*
        affMat S.d (S.V.galMod n σ)⁻¹.val 0 =
      (τ : ZMod n) • (a' ᵥ* (S.M i j).map (Int.castRingHom (ZMod n)))

/-- Galois conjugation admits a masked pad often. -/
def Saves (pad : B.Pad) : Prop :=
  Often (B.s : ℝ)⁻¹ fun σ =>
    σ ∈ GK S.K ∧ ∃ h : σ ∈ GK S.F, ∃ (pad' : B.Pad) (τ : (ZMod B.n)ˣ),
      B.Masked pad' ∧ ∀ i t, S.Rel ⟨σ, h⟩ τ i (pad i t) (pad' i t)

end Seed

def NoLift : Prop :=
  ∀ᶠ s : ℕ in atTop, ∀ B : Board, B.s = s → B.Valid →
    ∀ (S : Seed B) (κ : (ZMod B.n)ˣ), S.Activates κ →
      ∀ pad, B.Reference pad → S.Saves pad → False

end OAI.NumberTheory.Transcendence.Exponential.Lift

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Probe.Spec
section

/-!
# Packet obstruction interface

A polynomial-size displacement model with the given capacity imbalance is impossible
if packets and their covariances to a path drive are available at all primes in a
certain range admitting p-adic embeddings of a fixed number field (the range and
scale fixed before the model).

In the proof, split primes are combined to build finite probes reference-surjective
but often masked. The contradiction then runs through the lift and circuit.

This is a technical assembly node, not a targeted transcendence statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter Arith

/-- Availability condition at one prime, given a carrier seed `S` and a
subgroup `Γ` fixing `S.F`. No joint-distribution condition across primes. -/
def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)

def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False

end OAI.NumberTheory.Transcendence.Exponential.Probe

end
end
end
