import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part011JetSpan
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part024DiskExcursions
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part036PolylogShape
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part039ExponentialBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part053LatticeConstraints

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.PolynomialDenominators
section

/-!
# Polynomial families with bounded denominators

A rational polynomial family has a common denominator at each index and a
growth bound along the chosen scale. These conditions are stable under the
operations used to form the interpolation inputs for the encoding.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction MvPolynomial Filter

variable {I : Type} {σ κ : Type*}

structure BoundedDenominatorFamily (c : GrowthScale I) (δ : ℝ) (D : I → ℕ) (f : I → MvPolynomial σ ℚ) : Prop where
  plot : c.PolynomialBounds f δ
  clears : ∀ᶠ i in c.U, ∃ p : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) p = (D i : ℚ) • f i

namespace BoundedDenominatorFamily

variable {c : GrowthScale I} {δ : ℝ} {D E : I → ℕ} {f g : I → MvPolynomial σ ℚ}

lemma dvd (h : BoundedDenominatorFamily c δ D f) (hde : ∀ᶠ i in c.U, D i ∣ E i) : BoundedDenominatorFamily c δ E f where
  plot := h.plot
  clears := by
    filter_upwards [h.clears, hde] with i hi hd
    obtain ⟨p, hp⟩ := hi
    obtain ⟨n, hn⟩ := hd
    refine ⟨n • p, ?_⟩
    rw [map_nsmul, hp, hn, Nat.mul_comm, Nat.cast_mul, mul_smul]
    simp only [Nat.cast_smul_eq_nsmul]

lemma pow_le {j k : ℕ} (h : BoundedDenominatorFamily c δ (D ^ j) f) (hjk : j ≤ k) :
    BoundedDenominatorFamily c δ (D ^ k) f :=
  h.dvd (.of_forall fun i => pow_dvd_pow (D i) hjk)

lemma mul (h : BoundedDenominatorFamily c δ D f) (k : BoundedDenominatorFamily c δ E g) :
    BoundedDenominatorFamily c δ (D * E) (fun i => f i * g i) where
  plot := h.plot.mul k.plot
  clears := by
    filter_upwards [h.clears, k.clears] with i hi ki
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ki
    exact ⟨p * q, by rw [map_mul, hp, hq, Pi.mul_apply, Nat.cast_mul, smul_mul_smul_comm]⟩

lemma mul_prefix (h : BoundedDenominatorFamily c δ 1 f) (k : BoundedDenominatorFamily c δ D g) :
    BoundedDenominatorFamily c δ D (fun i => f i * g i) := by
  simpa only [one_mul] using h.mul k

lemma sub (h : BoundedDenominatorFamily c δ D f) (k : BoundedDenominatorFamily c δ D g) :
    BoundedDenominatorFamily c δ D (fun i => f i - g i) where
  plot := h.plot.sub k.plot
  clears := by
    filter_upwards [h.clears, k.clears] with i hi ki
    obtain ⟨p, hp⟩ := hi
    obtain ⟨q, hq⟩ := ki
    exact ⟨p - q, by rw [map_sub, hp, hq, smul_sub]⟩

lemma zero : BoundedDenominatorFamily c δ D (fun _ => (0 : MvPolynomial σ ℚ)) :=
  ⟨c.polynomialBounds_zero _, .of_forall fun _ => ⟨0, by simp⟩⟩

lemma neg (h : BoundedDenominatorFamily c δ D f) : BoundedDenominatorFamily c δ D (fun i => -f i) := by
  simpa only [zero_sub] using zero.sub h

lemma one (hδ : 0 ≤ δ) : BoundedDenominatorFamily c δ 1 (fun _ => (1 : MvPolynomial σ ℚ)) :=
  ⟨c.polynomialBounds_const _ hδ, .of_forall fun _ => ⟨1, by simp⟩⟩

lemma var (hδ : 0 ≤ δ) (j : σ) : BoundedDenominatorFamily c δ 1 (fun _ => X j) :=
  ⟨c.polynomialBounds_const _ hδ, .of_forall fun _ => ⟨X j, by simp⟩⟩

lemma pow_prefix (h : BoundedDenominatorFamily c δ 1 f) (hδ : 0 ≤ δ) (n : ℕ) :
    BoundedDenominatorFamily c δ 1 (fun i => f i ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact one hδ
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul_prefix h

lemma int {φ : I → MvPolynomial σ ℤ} (h : c.PolynomialBounds φ δ) :
    BoundedDenominatorFamily c δ 1 (fun i => map (Int.castRingHom ℚ) (φ i)) where
  plot := h.map _ fun _ => by simp
  clears := .of_forall fun i => ⟨φ i, by simp⟩

lemma rename (h : BoundedDenominatorFamily c δ D f) (u : σ → κ) :
    BoundedDenominatorFamily c δ D (fun i => rename u (f i)) where
  plot := h.plot.rename u
  clears := h.clears.mono fun _ ⟨p, hp⟩ =>
    ⟨MvPolynomial.rename u p, by rw [map_rename, hp, map_smul]⟩

lemma monomial (hδ : 0 ≤ δ) {x : I → κ → MvPolynomial σ ℚ}
    (hx : ∀ j, BoundedDenominatorFamily c δ D (fun i => x i j)) (m : κ →₀ ℕ) :
    BoundedDenominatorFamily c δ (D ^ m.degree) (fun i => monoEval m (x i)) := by
  induction m using Finsupp.induction_single_one with
  | zero =>
    simpa using one hδ
  | step m j ih =>
    simpa [monoEval_add, pow_succ] using ih.mul (hx j)

lemma monomial_prefix (hδ : 0 ≤ δ) {x : I → κ → MvPolynomial σ ℚ}
    (hx : ∀ j, BoundedDenominatorFamily c δ 1 (fun i => x i j)) (m : κ →₀ ℕ) :
    BoundedDenominatorFamily c δ 1 (fun i => monoEval m (x i)) := by
  simpa only [one_pow] using monomial hδ hx m

end BoundedDenominatorFamily
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.TwoStageEncoding
section

/-!
# Two-stage encoding

The first stage activates the coordinates used in both test specializations.
The second stage can also activate the extra coordinates. The transition bounds
control the two stages simultaneously.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open Filter Polylogarithm Calibration

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet c z t tc L}

/-- Switching-on laws at junctions with more elementary codes.
The flag perturbation at a junction is tiny. -/
structure TransitionBounds {h : ℕ} {sel : Fin h → Fin n} (d : PolylogEncodingShape h sel)
    (code : Bool → d.shape.Code) (H : ℝ) (F : TorusCenters n) : Prop where
  first : ∀ arc, d.shape.Close H
    (d.shape.flag 0 (F.ℓ arc false false))
    (d.shape.flag (code false) (F.ℓ arc false false))
  second : d.shape.Close H
    (d.shape.flag (code false) (F.ℓ true true false))
    (d.shape.flag (code true) (F.ℓ true true false))

/-- The two-stage encoding uses the torus centers supplied by the preset. -/
structure TwoStageEncoding (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) where
  preset : Preset B
  /-- Codes. `false`: initial segment; `true`: full. -/
  code : I → Bool → d.shape.Code
  /-- Exact slot-wise initial segment law. -/
  first (i o r) : code i false o r = if d.extra r then 0 else code i true o r
  exp_ok (i full o r) : ∀ m ∈ (code i full o r).support, ExpOK (d.extra r) (c.k i) c.a m
  /-- Polynomial budget -/
  cap : ∃ C : ℕ, ∀ᶠ i in c.U, ∀ full, d.shape.CodeBounds (code i full) (c.k i ^ C)
  junction : ∀ᶠ i in c.U, ∀ s ∈ c.interval, ∀ σ u y,
    (preset.torusCenters i σ u y).RegularSplit (c.k i) c.a s →
      TransitionBounds d (code i) (c.k i ^ (1 + c.a / 16)) (preset.torusCenters i σ u y)

namespace TwoStageEncoding

variable {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d)
variable {i : I} {o : d.O} {r : d.shape.In} {m : ThetaLimit n →₀ ℕ} {full : Bool}

lemma extra_le (hm : m ∈ (g.code i full o r).support) : d.extra r ≤ full := by
  cases full
  · by_cases hr : d.extra r = true
    · simp [g.first, hr] at hm
    · simp [Bool.eq_false_iff.mpr hr]
  · simp

lemma support_ok (hm : m ∈ d.shape.support (g.code i full)) :
    ∃ b ≤ full, ExpOK b (c.k i) c.a m := by
  obtain ⟨o, r, h⟩ := d.shape.mem_support.mp hm
  exact ⟨_, g.extra_le h, g.exp_ok _ _ _ _ _ h⟩

lemma fits (hm : m ∈ d.shape.support (g.code i full)) :
    Fits full (c.k i) c.a m := by
  obtain ⟨b, h, ok⟩ := g.support_ok hm
  rcases eq_or_ne b full with rfl | hne
  · exact ok.fits
  · obtain ⟨rfl, rfl⟩ : b = false ∧ full = true := by
      revert h hne
      cases b <;> cases full <;> decide
    exact ok.fits.arc (c.one_lt_k i).le (c.a_lt.le.trans (by norm_num))

lemma pos (hm : m ∈ d.shape.support (g.code i full)) :
    0 < m .u := by
  obtain ⟨_, _, ok⟩ := g.support_ok hm
  exact ok.pos

lemma prefix_ok (hm : m ∈ d.shape.support (g.code i false)) :
    ExpOK false (c.k i) c.a m := by
  obtain ⟨_ | _, h, ok⟩ := g.support_ok hm
  · exact ok
  · exact (not_le_of_gt (by decide) h).elim

lemma coeff_w (hr : d.extra r = false) (hw : m .w ≠ 0) :
    (g.code i full o r).coeff m = 0 := by
  by_contra h
  have h' := (g.exp_ok _ _ _ _ _ (MvPolynomial.mem_support_iff.mpr h)).independent
  rw [hr] at h'
  exact hw h'

end TwoStageEncoding

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.InterpolationInput
section

/-!
# Polynomials for the contact encoding

Construct the interpolation inputs from the contact equations, a polynomial
vanishing at the common parameter, and the arc and quotient polynomials.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction MvPolynomial

/-- One page of input data. -/
structure InterpolationInput (r : FilteredTestSystem) where
  f : Fin r.w → MvPolynomial (Coord r.n) ℤ
  g : MvPolynomial Unit ℤ
  path : Coord r.n → MvPolynomial Unit ℚ
  divide : Fin r.w → MvPolynomial Unit ℚ

namespace InterpolationInput

variable {r : FilteredTestSystem} (p : InterpolationInput r)

def N (j : r.Mons) : MvPolynomial Unit ℚ :=
  monoEval j.val p.path

def q (j : Fin r.w × r.Mons) : MvPolynomial Unit ℚ :=
  p.divide j.1 * p.N j.2

/-- Polynomials prescribing the jets, in the parameter and coordinate variables. -/
def jetPolynomials (out : Bool) : r.shape.In → MvPolynomial (Option (Coord r.n)) ℚ
  | .inl (.x j) =>
      if out then 0 else rename some (monoEval j.val X)
  | .inl (.i j) =>
      if out then 0 else rename some (map (Int.castRingHom ℚ) (p.f j.1) * monoEval j.2.val X)
  | .inl (.t j) =>
      if out then 0 else X none ^ j.val
  | .inl (.v j) =>
      if out then X none ^ j.val else 0
  | .inl (.b j) =>
      if out then -(X none ^ j.val) else
        rename (fun _ => none) (map (Int.castRingHom ℚ) p.g) ^ r.R * (X none ^ j.val)
  | .inl (.g j) =>
      if out then 0 else rename (fun _ => none) (p.N j)
  | .inl (.q j) =>
      if out then rename (fun _ => none) (p.q j) else 0
  | .inr j =>
      if out then 0 else rename some (monoEval j.val (fun l => -(X (.inr (r.sel l)) - 1)))

variable {I : Type}

open Filter

/-- Cost with denominators. -/
structure ScoreSystem (c : GrowthScale I) (D : I → ℕ) (pages : I → InterpolationInput r) : Prop where
  f (j) : c.PolynomialBounds (fun i => (pages i).f j) 0
  g : c.PolynomialBounds (fun i => (pages i).g) 0
  path (j) : BoundedDenominatorFamily c (1 - c.a / 2) D (fun i => (pages i).path j)
  divide (j) : BoundedDenominatorFamily c (1 - c.a / 2) D (fun i => (pages i).divide j)

namespace ScoreSystem

variable {c : GrowthScale I} {D : I → ℕ} {pages : I → InterpolationInput r}

lemma along (h : ScoreSystem c D pages)
    {J : Type} {V : Ultrafilter J} {u : J → I} (hu : Tendsto u V c.U) :
    ScoreSystem (c.along u hu) (fun j => D (u j)) (fun j => pages (u j)) where
  f j := (h.f j).along hu
  g := h.g.along hu
  path j := ⟨(h.path j).plot.along hu, hu.eventually (h.path j).clears⟩
  divide j := ⟨(h.divide j).plot.along hu, hu.eventually (h.divide j).clears⟩

lemma N (h : ScoreSystem c D pages) (j) :
    BoundedDenominatorFamily c (1 - c.a / 2) (D ^ r.R) (fun i => (pages i).N j) :=
  (BoundedDenominatorFamily.monomial (by linarith only [c.a_lt]) h.path j.val).pow_le
    (j.le.trans (Nat.sub_le ..))

lemma q (h : ScoreSystem c D pages) (j) :
    BoundedDenominatorFamily c (1 - c.a / 2) (D ^ (r.R + 1)) (fun i => (pages i).q j) := by
  rw [pow_succ']
  exact (h.divide j.1).mul (h.N j.2)

lemma jetPolynomialBounds (h : ScoreSystem c D pages) (out k) :
    BoundedDenominatorFamily c (if r.encodingShape.extra k then 1 - c.a / 2 else 0)
      (if r.encodingShape.extra k then D ^ (r.R + 1) else 1)
      (fun i => (pages i).jetPolynomials out k) := by
  have hx (j : r.Mons) : BoundedDenominatorFamily c 0 1 (fun _ => monoEval j.val X) :=
    BoundedDenominatorFamily.monomial_prefix le_rfl (fun k => BoundedDenominatorFamily.var le_rfl k) j.val
  have ht (j : Fin r.R) :
      BoundedDenominatorFamily c 0 1 (fun _ => X (none : Option (Coord r.n)) ^ j.val) :=
    (BoundedDenominatorFamily.var le_rfl none).pow_prefix le_rfl j.val
  rcases k with (⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩) | j <;> cases out
  · exact (hx j).rename some
  · exact BoundedDenominatorFamily.zero
  · exact ((BoundedDenominatorFamily.int (h.f j.1)).mul_prefix (hx j.2)).rename some
  · exact BoundedDenominatorFamily.zero
  · exact ht j
  · exact BoundedDenominatorFamily.zero
  · exact BoundedDenominatorFamily.zero
  · exact ht j
  · exact (((BoundedDenominatorFamily.int h.g).rename (fun _ => none)).pow_prefix le_rfl r.R).mul_prefix (ht j)
  · exact (ht j).neg
  · exact ((h.N j).pow_le (Nat.le_succ _)).rename (fun _ => none)
  · exact BoundedDenominatorFamily.zero
  · exact BoundedDenominatorFamily.zero
  · exact (h.q j).rename (fun _ => none)
  · have hu (l : Fin r.h) :
        BoundedDenominatorFamily c 0 1 (fun _ => -(X (.inr (r.sel l) : Coord r.n) - 1)) :=
      ((BoundedDenominatorFamily.var le_rfl _).sub (BoundedDenominatorFamily.one le_rfl)).neg
    exact (BoundedDenominatorFamily.monomial_prefix le_rfl hu j.val).rename some
  · exact BoundedDenominatorFamily.zero

end ScoreSystem
end InterpolationInput
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.JetRealization
section

/-!
# An encoding with prescribed jet values

The input polynomials prescribe the values of polylogarithm lifts at the two
selected endpoints. The auxiliary definition compares jets of torus polynomials
with the jets of the lifts in the relevant degrees. A single multiplier jet
serves all the input polynomials.
-/

noncomputable section

open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

open Filter Polylogarithm Calibration

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet c z t tc L}

variable {h : ℕ} {sel : Fin h → Fin n}

abbrev JetPolynomial (n : ℕ) := MvPolynomial (Option (Coord n)) ℚ

/-- Payloads: expressions to transmit as jets. -/
abbrev JetPolynomials (d : PolylogEncodingShape h sel) := d.O → d.shape.In → JetPolynomial n

/-- JetPolynomials costs:
* initial segment slots: subpower degree and log length, integral;
* extra slots: bigger budget and denominator D allowed. -/
abbrev JetPolynomialBounds (c : GrowthScale I) (D : I → ℕ) (extra : Bool) (f : I → JetPolynomial n) :=
  RankEstimates.BoundedDenominatorFamily c (if extra then 1 - c.a / 2 else 0) (if extra then D else 1) f

def JetPolynomialFamilyBounds (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) (F : I → JetPolynomials d) : Prop :=
  ∀ o r, JetPolynomialBounds c B.D (d.extra r) (fun i => F i o r)

def jetPolynomialCoordinates : Option (Coord n) → ThetaLimit n := (·.elim .t ThetaLimit.x)

def readout (R : ℕ) (q : ThetaLimit n → ℂ) :
    JetPolynomial n →ₐ[ℚ] Jet (ThetaLimit n) (R-1) ℂ :=
  MvPolynomial.aeval (Jet.expCoordinate (R-1) (tatePeriod) q ∘ jetPolynomialCoordinates)

def commonMultiplierJet (R : ℕ) (q : ThetaLimit n → ℂ) : Jet (ThetaLimit n) (R-1) ℂ :=
  R.factorial * Jet.expCoordinate (R-1) (tatePeriod) q .u * Jet.expCoordinate (R-1) (tatePeriod) q .j ^ R

/-- Desired lift through degrees below level r (only those matter). -/
def target (R r : ℕ) (q : ThetaLimit n → ℂ) (f : JetPolynomial n) : Jet (ThetaLimit n) (R-1) ℂ :=
  ((tatePeriod)⁻¹ ^ r) • (commonMultiplierJet R q * readout R q f)

/-- JetErrorBound at one endpoint. -/
structure JetErrorBound (k a s : ℝ) (d : PolylogEncodingShape h sel) (L : d.shape.Lifts ℂ)
    (q : ThetaLimit n → ℂ) (arc : Bool) (F : JetPolynomials d) : Prop where
  multiplier_coeff_le (m) : ‖Jet.coeff m (commonMultiplierJet d.R q)‖ ≤ 1
  multiplier_constant_norm_ge : Real.exp (-(3 * k ^ s)) ≤ ‖Jet.constant (commonMultiplierJet d.R q)‖
  small (o r m) : ‖(L o r).coeff m‖ ≤ Real.exp (-(k ^ s / 4))
  error (o r) (m : ThetaLimit n →₀ ℕ) (h : m.degree < d.shape.level r) :
    ‖(L o r).coeff m - (if d.extra r ≤ arc then
      Jet.coeff m (target d.R (d.shape.level r) q (F o r)) else 0)‖ ≤
      Real.exp (-(k ^ (1 + a / 16)))

def RealizesPolynomials {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel} (g : TwoStageEncoding B d)
    (F : I → JetPolynomials d) : Prop :=
  ∀ᶠ i in c.U, ∀ s ∈ c.interval, ∀ σ u y,
    let X := g.preset.torusCenters i σ u y
    X.RegularSplit (c.k i) c.a s → ∀ arc,
      JetErrorBound (c.k i) c.a s d
        (d.shape.lifts (g.code i arc) (X.ℓ arc true arc))
        (X.q arc true arc) arc (F i)

/-- Assembly node. -/
def JetRealization : Prop :=
  ∀ {I : Type} {p n L : ℕ} [Fact p.Prime]
    {c : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet c z t tc L}
    (B : Calibration.Base P) (d : PolylogEncodingShape P.h P.sel) (F : I → JetPolynomials d),
    JetPolynomialFamilyBounds B d F → ∃ g : TwoStageEncoding B d, RealizesPolynomials g F

end OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding

end
end
