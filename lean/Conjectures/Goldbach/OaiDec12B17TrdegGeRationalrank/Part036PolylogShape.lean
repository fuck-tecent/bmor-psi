import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.DeriveFintype
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusCoordinates
section

/-!
# Torus coordinates and specialization corners

Two coordinates take the values 1 or 2 to select successive sets of
monomials. The archimedean corner points carry chosen logarithms
normalized by the Tate period.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

/-- Coordinates are ordered here just for specifying definitions. -/
inductive ThetaLimit (n : ℕ)
  /-- y,v coordinates (the y indexed by inl). -/
  | x : Fin n ⊕ Fin n → ThetaLimit n
  /-- ArithmeticArcs. -/
  | t
  /-- LogScale. -/
  | u
  /-- Binary digit. -/
  | b
  /-- Short factorial helper. -/
  | j
  /-- Denominator shaper. -/
  | c
  /-- First shutter: 2 → 1 for initial segment. -/
  | v
  /-- Second shutter: 2 → 1 to launch extras. -/
  | w
  deriving DecidableEq, Fintype

namespace Calibration

open PolyAction

variable {n : ℕ}

/-- Exponent budget per unit ramp. Prefix arguments are small and C-free.
When arc-comparing, one may use more shapes. -/
def band (extra : Bool) (k a : ℝ) : ThetaLimit n → ℝ := fun q =>
  if q = .c then
    if extra then k ^ (a / 8) else 0
  else
    if q = .j ∨ extra = false then k ^ (20 * a)
    else k ^ (1 - a / 3)

def Fits (extra : Bool) (k a : ℝ) (m : ThetaLimit n →₀ ℕ) : Prop :=
  ∀ q, (m q : ℝ) ≤ band extra k a q * m .u

/-- Allowed shapes for arguments moving the selected shutter. -/
structure ExpOK (extra : Bool) (k a : ℝ) (m : ThetaLimit n →₀ ℕ) : Prop where
  fits : Fits extra k a m
  pos : 0 < m .u
  active : 0 < m (if extra then .w else .v)
  independent : m (if extra then .v else .w) = 0

/-- The common and arc centers, selected by `false` and `true`, respectively. -/
structure TorusCenters (n : ℕ) where
  x : Bool → Fin n ⊕ Fin n → ℂ
  t : Bool → ℂ
  u : ℂ
  J : ℕ
  D : ℕ

namespace TorusCenters

variable (F : TorusCenters n)

def q (arc v w : Bool) : ThetaLimit n → ℂ
  | .x i => F.x arc i
  | .t => F.t arc
  | .u => F.u
  | .b => 2
  | .j => F.J
  | .c => (F.D : ℂ)⁻¹
  | .v => if v then 1 else 2
  | .w => if w then 1 else 2

def ℓ (arc v w : Bool) (i : ThetaLimit n) : ℂ :=
  Complex.log (F.q arc v w i) / tatePeriod

/-- The centers lie in the torus, with decay bounds for admissible monomials. -/
structure RegularSplit (k a s : ℝ) : Prop where
  ne (arc v w : Bool) (i) : F.q arc v w i ≠ 0
  small (arc v w : Bool) (i) : ‖F.ℓ arc v w i‖ ≤ k ^ 2
  decay (arc v w : Bool) (m) (fits : Fits arc k a m) :
    ‖monoEval m (F.q arc v w)‖ ≤ Real.exp (-(k ^ s / 2 * m .u))
  u_lower : Real.exp (-(5 / 4 * k ^ s)) ≤ ‖F.u‖
  u_upper : ‖F.u‖ ≤ Real.exp (-(3 / 4 * k ^ s))

lemma RegularSplit.exp {F : TorusCenters n} {k a s : ℝ} (h : F.RegularSplit k a s)
    (arc v w : Bool) (i : ThetaLimit n) :
    Complex.exp (tatePeriod * F.ℓ arc v w i) = F.q arc v w i := by
  rw [ℓ, mul_div_cancel₀ _ tatePeriod_ne_zero, Complex.exp_log (h.ne arc v w i)]

end TorusCenters

variable {extra : Bool} {k a : ℝ} {m m₂ : ThetaLimit n →₀ ℕ}

lemma band_nonneg (hk : 0 ≤ k) (q : ThetaLimit n) : 0 ≤ band extra k a q := by
  unfold band
  split_ifs <;> positivity

lemma band_mono (hk : 1 ≤ k) (ha : a ≤ 1 / 24) (q : ThetaLimit n) :
    band false k a q ≤ band true k a q := by
  have hk0 : 0 ≤ k := by linarith
  by_cases hc : q = .c
  · simpa [band, hc] using Real.rpow_nonneg hk0 (a / 8)
  by_cases hj : q = .j
  · simp [band, hj]
  simp only [band, ite_eq_right hc, hj, false_or, Bool.true_eq_false, ↓reduceIte]
  exact Real.rpow_le_rpow_of_exponent_le hk (by linarith)

lemma Fits.add (h : Fits extra k a m) (h₂ : Fits extra k a m₂) :
    Fits extra k a (m + m₂) := by
  intro q
  rw [Finsupp.add_apply, Finsupp.add_apply, Nat.cast_add, Nat.cast_add, mul_add]
  exact add_le_add (h q) (h₂ q)

lemma Fits.arc (h : Fits false k a m) (hk : 1 ≤ k) (ha : a ≤ 1 / 24) : Fits true k a m :=
  fun q => (h q).trans (mul_le_mul_of_nonneg_right (band_mono hk ha q) (Nat.cast_nonneg _))

end Calibration
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusSpecialization
section

/-!
# Common and arc specializations of torus coordinates

An archimedean place can specialize the packet at the common center or an
arc center. Their relation is given by the arc interpolation polynomials.
The centers agree at the selected finite places.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open Filter OAI.NumberTheory.Transcendence.Schanuel.Places

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

structure Base (P : Packet c z t tc L) where
  t_ne : t ≠ 0
  t_lt : ‖t‖ < 1
  tc_alg : IsAlgebraic ℚ tc
  D : I → ℕ
  D_pos (i) : 0 < D i
  D_coprime (i) : Nat.Coprime p (D i)
  D_log : c.Rate (fun i => Real.log (D i)) (1 - c.a / 2)
  X : I → Coord n → Polynomial ℂ
  coeff_zero (i j) : (X i j).coeff 0 = 1
  eval_tc (i j) : (X i j).eval tc = P.b i j
  paid : ∀ᶠ i in c.U, ∀ a σ, σ ∈ P.bag i a → ∀ j h, ‖σ ((X i j).coeff h)‖ ≤ 1
  budget : ∃ β : I → Place → ℝ, c.Sub (fun i => (P.μ i).toLaw.mean (β i)) ∧
    ∀ᶠ i in c.U, Light (β i) ∧ ∀ v, 0 ≤ β i v ∧
      ∀ j h, v.log ((X i j).coeff h) ≤ h * β i v

variable {P : Packet c z t tc L}

structure Preset (B : Base P) where
  J : I → ℕ
  J_pos (i) : 0 < J i
  J_log : c.Rate (fun i => Real.log (J i)) (8 * c.a)

def Base.arc (B : Base P) (i : I) (σ : Arch) (y : ℂ) (j : Coord n) : ℂ :=
  (B.X i j).eval₂ σ.toAlgHom.toRingHom y

def Preset.torusCenters {B : Base P} (A : Preset B) (i : I) (σ : Arch) (u y : ℂ) :
    TorusCenters n where
  x arc := if arc then B.arc i σ y else σ ∘ P.b i
  t arc := if arc then y else σ tc
  u := u
  J := A.J i
  D := B.D i

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape
section

/-!
# Shape of the polylogarithm encoding

Specialize the polylogarithm coordinate shape to a selected set of variables.
The encoding can reserve some scalar coordinates for its second stage.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

structure PolylogEncodingShape {n : ℕ} (h : ℕ) (sel : Fin h → Fin n) where
  S : Type
  O : Type
  [finS : Fintype S]
  [decS : DecidableEq S]
  [finO : Fintype O]
  [decO : DecidableEq O]
  R : ℕ
  d : ℕ
  D : ℕ
  D_pos : 0 < D
  poly_le : D + d ≤ R
  index : S → ℕ
  index_pos : ∀ i, 0 < index i
  index_le : ∀ i, index i ≤ R
  extraS : S → Bool

namespace PolylogEncodingShape

instance fieldbpd103p0 : OAI.projectionType (@finS) := @finS
instance fieldbpd103p1 : OAI.projectionType (@decS) := @decS
instance fieldbpd103p2 : OAI.projectionType (@finO) := @finO
instance fieldbpd103p3 : OAI.projectionType (@decO) := @decO

variable {n h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)

abbrev shape : Polylogarithm.Shape :=
  { d with Q := ThetaLimit n, Y := Fin h, sel := fun j => ThetaLimit.x (.inl (sel j)) }

def extra : d.shape.In → Bool := Sum.elim d.extraS (fun _ => false)

@[simp] lemma extra_inl (s) : d.extra (.inl s) = d.extraS s := rfl

@[simp] lemma extra_inr (j) : d.extra (.inr j) = false := rfl

end PolylogEncodingShape

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
