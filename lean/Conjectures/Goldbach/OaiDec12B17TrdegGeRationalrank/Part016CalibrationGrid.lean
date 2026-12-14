import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part057Measurement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part062Length
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part002ConcentrationSpec

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.GrowthScale
section

/-!
# Ultrafilter growth scales

A scale indexed by an ultrafilter tends to infinity and is at least two
everywhere. A positive margin below 1/10000 is carried by the scale for the
estimates. A sequence has power growth of order at most d when every larger
exponent eventually bounds its norm. Taking d = 0 gives subpower growth.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-- Index the proof along an ultrafilter. -/
structure GrowthScale (I : Type := ℕ) where
  U : Ultrafilter I
  k : I → ℝ
  k_large (i) : 2 ≤ k i
  grows : Tendsto k U atTop
  a : ℝ
  a_pos : 0 < a
  a_lt : a < (1/10000 : ℝ)

namespace GrowthScale

variable {I : Type} (C : GrowthScale I)

lemma k_pos (i) : 0 < C.k i := zero_lt_two.trans_le (C.k_large i)
lemma one_lt_k (i) : 1 < C.k i := one_lt_two.trans_le (C.k_large i)

/-- Thermal/logarithmic profile analysis often rescales by log k. -/
def lk (i : I) : ℝ := Real.log (C.k i)

lemma lk_pos (i) : 0 < C.lk i := Real.log_pos (C.one_lt_k i)

/-- Corresponding ramp; `ramp.log` is the log-scale. -/
def ramp : LogScale C.U := ⟨C.k, C.grows⟩

lemma lk_grows : Tendsto C.lk C.U atTop := C.ramp.log.grows

/-- Reindex the clock along a map respecting ultrafilters. -/
def along {J : Type} {V : Ultrafilter J} (j : J → I)
    (h : Tendsto j V C.U) : GrowthScale J where
  U := V
  k := C.k ∘ j
  k_large _ := C.k_large _
  grows := C.grows.comp h
  a := C.a
  a_pos := C.a_pos
  a_lt := C.a_lt

variable {A : Type*} [Norm A]

/-- At most power growth of order d+o(1). -/
def Rate (f : I → A) (d : ℝ) : Prop :=
  ∀ e : ℝ, d < e → ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ e

/-- Subpower growth. -/
abbrev Sub (f : I → A) := C.Rate f 0

/-- At most polynomial growth. -/
def Poly (f : I → A) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ d

lemma rate_iff (f : I → A) (d : ℝ) :
    C.Rate f d ↔ ∀ e : ℝ, d < e → C.ramp.log.Bound (seqGerm C.U f) e := by
  simp_rw [LogScale.bound_log]
  rfl

lemma sub_iff (f : I → A) :
    C.Sub f ↔ C.ramp.log.Sub (seqGerm C.U f) :=
  (C.ramp.sub_log _).symm

lemma poly_iff (f : I → A) :
    C.Poly f ↔ C.ramp.log.Mild (seqGerm C.U f) := by
  change _ ↔ ∃ d : ℝ, 0 < d ∧ C.ramp.log.Bound (seqGerm C.U f) d
  simp_rw [LogScale.bound_log]
  rfl

variable {C} {f : I → A} {d e : ℝ}

lemma Rate.mono (h : C.Rate f d) (hde : d ≤ e) : C.Rate f e :=
  fun _ hc ↦ h _ (hde.trans_lt hc)

lemma Rate.poly (h : C.Rate f d) : C.Poly f := by
  obtain ⟨e, he⟩ := exists_gt (max d 0)
  exact ⟨e, (lt_of_le_of_lt (le_max_right ..) he), h _ (lt_of_le_of_lt (le_max_left ..) he)⟩

lemma rate_of (h : ∀ᶠ i in C.U, ‖f i‖ ≤ C.k i ^ d) : C.Rate f d :=
  fun _ he ↦ h.mono fun i hi ↦ hi.trans <| Real.rpow_le_rpow_of_exponent_le (C.one_lt_k i).le he.le

lemma Poly.rate (h : C.Poly f) : ∃ d : ℝ, 0 < d ∧ C.Rate f d := by
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, rate_of h⟩

end GrowthScale
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ExponentialCoordinates
section

/-!
# Coordinates for the p-adic exponential graph

A finite tuple `z` gives the paired coordinates `(exp z, 1 + z)` used in the
arithmetic approximation.
-/

section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open NormedSpace

abbrev Coord (n : ℕ) := Fin n ⊕ Fin n

variable {p n : ℕ} [Fact p.Prime]

noncomputable def exponentialCoordinates (z : Fin n → ℂ_[p]) : Coord n → ℂ_[p] :=
  Sum.elim (exp ∘ z) (fun i => 1 + z i)

@[simp] theorem exponentialCoordinates_inl (z : Fin n → ℂ_[p]) (i : Fin n) :
    exponentialCoordinates z (.inl i) = exp (z i) := rfl

@[simp] theorem exponentialCoordinates_inr (z : Fin n → ℂ_[p]) (i : Fin n) :
    exponentialCoordinates z (.inr i) = 1 + z i := rfl

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.IntegralScale
section

/-!
# An integral scale with a positive margin

The real scale controls growth estimates. Its integer values supply the arithmetic calibration.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter

structure IntegralScale where
  U : Ultrafilter ℕ
  k : ℕ → ℕ
  k_large : ∀ n, 2 ≤ k n
  grows : Tendsto k U atTop
  a : ℝ
  a_pos : 0 < a
  a_lt : a < (1 / 10000 : ℝ)

abbrev IntegralScale.clock (d : IntegralScale) : GrowthScale ℕ where
  U := d.U
  k n := d.k n
  k_large n := by exact_mod_cast d.k_large n
  grows := tendsto_natCast_atTop_atTop.comp d.grows
  a := d.a
  a_pos := d.a_pos
  a_lt := d.a_lt

/-- Interval for the depth exponent of the ramp. -/
def GrowthScale.interval {I : Type} (c : GrowthScale I) : Set ℝ :=
  Set.Icc (1 - c.a / 4) (1 - c.a / 8)

lemma GrowthScale.interval_mem {I : Type} (c : GrowthScale I) {s : ℝ} (h : s ∈ c.interval) :
    1 - c.a / 4 ≤ s ∧ s ≤ 1 - c.a / 8 :=
  h

/-- Uniform activity floor from the thermal grid. -/
def GrowthScale.activity {I : Type} (c : GrowthScale I) : ℝ :=
  c.a / 48

lemma GrowthScale.activity_pos {I : Type} (c : GrowthScale I) : 0 < c.activity :=
  div_pos c.a_pos (by norm_num)

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ApproximationData
section

/-!
# Arithmetic approximation and Kummer shifts

The packet specifies approximating points, roots for selected multiplicative
coordinates, and compatible p-adic embeddings. The concentration estimate gives
enough mass to embeddings realizing each prescribed shift.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter

structure Packet.Data {I : Type} (p n : ℕ) [Fact p.Prime] (L : ℕ) where
  h : ℕ
  sel : Fin h → Fin n
  b : I → Coord n → ℂ
  μ : I → ProductFormula.Law p
  u : I → ℕ
  m : I → ℕ
  ζ : I → ℂ
  r : I → Fin h → ℂ

variable {I : Type} {p n : ℕ} [Fact p.Prime]

/-- Embeddings reaching both the prescribed sheet and the prescribed
shift of the grid. -/
def Packet.site (c : GrowthScale I) (z : Fin n → ℂ_[p]) (t : ℂ_[p]) (tc : ℂ)
    {L : ℕ} (D : Packet.Data (I := I) p n L)
    (i : I) (a : Fin D.h → ℕ) : Set (ProductFormula.PadicAlgEquiv p) :=
  {σ | σ tc = t ∧
    (∀ j, dist (σ (D.b i j)) (exponentialCoordinates z j) ≤ Real.exp (-c.k i)) ∧
    ∀ j, ‖σ (D.r i j) / σ (D.ζ i) ^ (D.u i * a j) - 1‖ < 1}

structure Packet (c : GrowthScale I) (z : Fin n → ℂ_[p]) (t : ℂ_[p]) (tc : ℂ)
    (L : ℕ) extends Packet.Data (I := I) p n L where
  h_pos : 0 < h
  sel_inj : Function.Injective sel
  b_ne (i : I) (j) : b i j ≠ 0
  b_height (j) : c.Sub (fun i => (μ i).h (b i j))
  u_pos (i : I) : 0 < u i
  u_small : c.Sub (fun i => (u i : ℝ))
  m_large (i : I) : c.k i ^ c.a ≤ (L : ℝ) ^ m i
  m_le (i : I) : (L : ℝ) ^ m i ≤ (L : ℝ) * c.k i ^ c.a
  ζ_prim (i : I) : IsPrimitiveRoot (ζ i) (L ^ m i)
  r_pow (i : I) (j) : r i j ^ (L ^ m i) = b i (.inl (sel j))
  hits : ∀ᶠ i in c.U, ∀ a,
    c.k i ^ (1000 * c.a - 1) ≤ (μ i).mass (Packet.site c z t tc toData i a)

variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ} {L : ℕ}

abbrev Packet.bag (P : Packet c z t tc L) := Packet.site c z t tc P.toData

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Counterexample
section

/-!
# Transverse counterexamples to p-adic Schanuel

We record the algebraic and tangent conditions of the tuples obtained by the
rank reduction. The contradiction argument rules out such tuples that stay
counterexamples under scaling by every nonnegative power of `p`.
-/

section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open NormedSpace PadicComplex MvPolynomial

section
variable {n : ℕ} {F : Type*} [Field F]

/-- Tangency to the algebraic locus over the rationals, using integer equations. -/
def IsTangent (x v : Coord n → F) : Prop :=
  ∀ P : MvPolynomial (Coord n) ℤ, aeval x P = 0 →
    ∑ i, aeval x (pderiv i P) * v i = 0

/-- `dlog y - dz` on tangents. -/
def delta (x v : Coord n → F) (i : Fin n) : F :=
  v (.inl i) / x (.inl i) - v (.inr i)

/-- Transversality at a point of a field:
injectivity of `delta` on tangents; moreover,
for any derivation moving some `y`, and `H := ker r` defined over the constants with
`delta (Dx)` in `H`, not all of `H` is hit by `delta` on tangents. -/
structure Transverse [CharZero F] (x : Coord n → F) : Prop where
  inj : ∀ v, IsTangent x v → delta x v = 0 → v = 0
  miss (D : Derivation ℚ F F) (h : ∃ i, D (x (.inl i)) ≠ 0)
    {J : Type} [Fintype J] (r : J → Fin n → F) (hr : ∀ j i, D (r j i) = 0)
    (hd : ∀ j, ∑ i, r j i * delta x (D ∘ x) i = 0) :
    ∃ w : Fin n → F, (∀ j, ∑ i, r j i * w i = 0) ∧
      ∀ v, IsTangent x v → delta x v ≠ w

end

/-- Tuple with desired properties for the proof by contradiction.
Notably we have `Transverse` for any tuple with the same relations over ℤ. -/
structure Counterexample (p n : ℕ) [Fact p.Prime] (z : Fin n → ℂ_[p]) : Prop where
  small : ∀ i, ‖z i‖ < expRadius p
  norm_point : ∀ i, ‖exponentialCoordinates z i‖ = 1
  alg : ∀ i, IsAlgebraic ℚ_[p] (z i)
  alg_exp : ∀ i, IsAlgebraic ℚ_[p] (exp (z i))
  varies : ∃ i, Transcendental ℚ (exp (z i))
  transverse {F : Type} [Field F] [CharZero F] (x : Coord n → F)
    (hx : ∀ P : MvPolynomial (Coord n) ℤ, aeval x P = 0 ↔ aeval (exponentialCoordinates z) P = 0) :
    Transverse x

/-- Refuting such candidates; we can assume stable under scaling by powers of p. -/
def NoScaledCounterexample : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (z : Fin n → ℂ_[p]),
    (∀ j : ℕ, Counterexample p n (fun i => (p : ℂ_[p]) ^ j * z i)) → False

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem
section

/-!
# Data for two-place calibration

Fix a growth scale, product-formula laws, and a finite family of subsets
with a lower bound on their p-adic mass. The archimedean calibration has
one slot and uses parameter `η = 16 * a`, so its slack is `a`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter OAI.NumberTheory.Transcendence.Schanuel

structure CalibrationProblem (p : ℕ) [Fact p.Prime] where
  d : IntegralScale
  μ : ℕ → ProductFormula.Law p
  P : Type
  [finiteP : Finite P]
  packet : ℕ → P → Set (ProductFormula.PadicAlgEquiv p)
  mass : ∀ᶠ n in d.U, ∀ s, d.clock.k n ^ (1000 * d.a - 1) ≤ (μ n).mass (packet n s)

instance fieldbpd85p0 : OAI.projectionType (@CalibrationProblem.finiteP) := @CalibrationProblem.finiteP

namespace CalibrationProblem

variable {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p)

abbrev plan : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan where
  U := j.d.U
  k := j.d.k
  k_large := j.d.k_large
  k_grows := j.d.grows
  η := 16 * j.d.a
  margin := by
    constructor
    · exact mul_pos (by norm_num) j.d.a_pos
    · linarith only [j.d.a_lt]
  μ n := (j.μ n).toLaw
  P := Unit
  packet _ _ := Set.univ
  mass n _ := by
    rw [Places.Law.mass_univ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (j.d.clock.one_lt_k n).le
      (by linarith only [j.d.a_lt])

lemma plan_a : j.plan.a = j.d.a := by
  unfold OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.a
  change 16 * _ / 16 = _
  ring

lemma plan_h (n : ℕ) : j.plan.h n = j.d.clock.k n ^ j.d.a := by
  rw [OAI.NumberTheory.Transcendence.Schanuel.Calibration.Plan.h, plan_a]
  rfl

abbrev waist (s : ℝ) (hs : s ∈ j.d.clock.interval) : OAI.NumberTheory.Transcendence.Schanuel.Calibration.Waist j.plan where
  β := s
  lower := by
    rw [plan_a]
    have hl : 1 - j.d.a / 4 ≤ s := hs.1
    linarith only [hl, j.d.a_pos]
  upper := by
    have hu : s ≤ 1 - j.d.a / 8 := hs.2
    linarith only [hu, j.d.a_pos]

end CalibrationProblem
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationGrid
section

/-!
# Simultaneous calibration on a Kummer grid

A packet gives simultaneous calibration requests at the points of a unisolvent grid.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel
variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}

open PolyAction OAI.NumberTheory.Transcendence.Schanuel

/-- Signed grid digits (normalized to natural numbers). -/
def Packet.digit (P : Packet D.clock z t tc L)
    (m : ℕ) {d : ℕ} (α : Mon (Fin P.h) d) (j : Fin P.h) : ℕ :=
  (MomentPacking.samplePoints _ _ α j : ZMod (L ^ P.m m)).val

/-- Calibration with requests at a degree `d` grid. -/
abbrev Packet.job (P : Packet D.clock z t tc L) (d : ℕ) : CalibrationProblem p where
  d := D
  μ := P.μ
  P := Mon (Fin P.h) d
  packet m α := P.bag m (P.digit m α)
  mass := P.hits.mono fun _ h _ => h _

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
