import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part011JetSpan
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part025JetSpecialization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part037FlagOperators
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part066JetRealization
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part067ResponseSpan
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part071DenominatorBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part078JacobianSpecialization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ModelReduction
section

/-!
# Coefficientwise reduction of the polynomial model

Transport a model over a sequence of lifts to its residue field by reducing the
coefficients. A uniform degree bound ensures that reduction commutes with the
algebraic constructions of the model.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags LocalJets RZ

variable {ι F : Type*} {u : Ultrafilter ι} [Field F] {s : Polylogarithm.Shape}

/-- Coefficientwise reduction. -/
def ModelReducesTo (p : Place (UltraGerm u ℂ) F) (H : ι → s.Lifts ℂ) (h : s.Lifts F) : Prop :=
  ∀ o j, MapsPolySeq p (fun i => H i o j) (h o j)

namespace ModelReducesTo

variable {p : Place (UltraGerm u ℂ) F} {H : ι → s.Lifts ℂ} {h : s.Lifts F}

lemma exists_of_mem (hl : ∀ i, s.Low (H i))
    (hc : ∀ o j d, seqGerm u (fun i => (H i o j).coeff d) ∈ p.dom) :
    ∃ h, ModelReducesTo p H h := by
  choose h hh using fun o j => MapsPolySeq.of_mem (fun i => (hl i o j).le) (hc o j)
  exact ⟨h, hh⟩

lemma low (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i)) : s.Low h := by
  intro o j
  refine (Nat.le_sub_one_iff_lt (s.level_pos j)).mp ?_
  exact (hm o j).totalDegree (fun i => Nat.le_sub_one_of_lt (hl i o j))

lemma zero (hz : ∀ o j d, MapsSeq p (fun i => (H i o j).coeff d) 0) : ModelReducesTo p H 0 := by
  intro o j d
  simpa [AddMonoidAlgebra.coeff_zero] using hz o j d

lemma lift (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i)) :
    ∃ h₀ : s.Lifts (sequenceRing p), H = (fun i => s.mapLifts (sequenceEval p i) h₀) ∧
      h = s.mapLifts (sequenceResidue p) h₀ := by
  choose h₀ _ ha hb using fun o j => (hm o j).lift (fun i => (hl i o j).le)
  exact ⟨h₀, funext fun i => funext fun o => funext fun j => congrFun (ha o j) i,
    funext fun o => funext fun j => hb o j⟩

variable {v : ι → s.Q → ℂ} {ℓ : s.Q → F}

lemma model (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i))
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.model (v i) (H i)).val)) (s.model ℓ h).val := by
  obtain ⟨v₀, rfl, rfl⟩ := MapsSeq.lift_family hv
  obtain ⟨h₀, rfl, rfl⟩ := hm.lift hl
  simp only [← s.map_model]
  exact maps_matrixResidue p (s.model v₀ h₀).val

lemma coor (hm : ModelReducesTo p H h) (hl : ∀ i, s.Low (H i))
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.model (v i) (H i))⁻¹.val)) (s.model ℓ h)⁻¹.val := by
  obtain ⟨v₀, rfl, rfl⟩ := MapsSeq.lift_family hv
  obtain ⟨h₀, rfl, rfl⟩ := hm.lift hl
  simp only [← s.map_model]
  exact maps_matrixResidue p (s.model v₀ h₀)⁻¹.val

lemma flag {c : ι → s.Code} (hm : ModelReducesTo p (fun i => s.lifts (c i) (v i)) h)
    (hv : ∀ j, MapsSeq p (fun i => v i j) (ℓ j)) :
    MapsMat p (matrixGerm u (fun i => (s.flag (c i) (v i))⁻¹.val)) (s.model ℓ h)⁻¹.val :=
  hm.coor (fun i => s.low_lifts (c i) (v i)) hv

end ModelReducesTo
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ContactJetData
section

/-!
# Jet data for polynomial contact

Contact data include coordinate jets, parameter jets, and the jets of a
polynomial arc. We also formulate the reduction of the data and their
discrepancies to a residue field.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction LocalJets RZ OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration MvPolynomial

abbrev CoordinateJet (r : FilteredTestSystem) (F : Type) [Field F] := Jet (Coord r.n) (r.R - 1) F
abbrev ParameterJet (r : FilteredTestSystem) (F : Type) [Field F] := Jet Unit (r.R - 1) F

structure ContactJetData (r : FilteredTestSystem) (F : Type) [Field F] where
  /-- Coordinates at a prototype center. -/
  x : Coord r.n → F
  t : F
  /-- Logarithms divided by τ. -/
  ℓ : ThetaLimit r.n → F
  τ : F
  /-- PolynomialContact jets. -/
  G : Fin r.w → CoordinateJet r F
  /-- The multiplier vanishing in the common case. -/
  m : ParameterJet r F
  /-- Jets of the arc. -/
  path : Coord r.n → ParameterJet r F
  /-- To match contact-restricted divided by multiplier. -/
  divide : Fin r.w → ParameterJet r F

variable {r : FilteredTestSystem}

def centeredCoordinateJet (r : FilteredTestSystem) (x : Coord r.n → ℂ) (j : Coord r.n) : CoordinateJet r ℂ :=
  Jet.expCoordinate _ tatePeriod x j

def centeredParameterJet (r : FilteredTestSystem) (t : ℂ) : ParameterJet r ℂ :=
  Jet.expCoordinate _ tatePeriod (fun _ => t) ()

/-- Use log-increment jets of the page polynomials. -/
def InterpolationInput.contactJetData (p : InterpolationInput r) (F : TorusCenters r.n) (arc : Bool) : ContactJetData r ℂ where
  x := F.x arc
  t := F.t arc
  ℓ := F.ℓ arc true arc
  τ := tatePeriod
  G j := aeval (centeredCoordinateJet r (F.x arc)) (p.f j)
  m := aeval (fun _ => centeredParameterJet r (F.t arc)) p.g ^ r.R
  path j := aeval (fun _ => centeredParameterJet r (F.t arc)) (p.path j)
  divide j := aeval (fun _ => centeredParameterJet r (F.t arc)) (p.divide j)

variable {F : Type} [Field F]

namespace ContactJetData

variable (c : ContactJetData r F)

def X [CharZero F] (j : Coord r.n) : CoordinateJet r F :=
  Jet.expCoordinate _ c.τ c.x j

def T [CharZero F] : ParameterJet r F :=
  Jet.expCoordinate _ c.τ (fun _ => c.t) ()

def N (arc : Bool) (j : r.Mons) : ParameterJet r F :=
  if arc then monoEval j.val c.path else 0

def q (arc : Bool) (j : Fin r.w × r.Mons) : ParameterJet r F :=
  c.divide j.1 * c.N arc j.2

lemma N_common (j) : c.N false j = 0 := rfl

lemma q_common (j) : c.q false j = 0 := by simp only [q, N_common, mul_zero]

end ContactJetData

/-- Log-increments along an arc. -/
structure ArcJet (r : FilteredTestSystem) (F : Type) [Field F] where
  W : Coord r.n → ParameterJet r F
  no_constant (j) : Jet.constant (W j) = 0

instance : Inhabited (ArcJet r F) := ⟨⟨fun _ => 0, fun _ => map_zero _⟩⟩

def ArcJet.along (b : ArcJet r F) : CoordinateJet r F →ₐ[F] ParameterJet r F :=
  Jet.subst b.W b.no_constant

namespace ContactJetData

variable (c : ContactJetData r F) (b : ArcJet r F)

def graph [CharZero F] (j : Fin r.n) :=
  c.τ • (b.W (.inl j) + algebraMap F _ (c.ℓ (.x (.inl j)))) -
    (b.along (c.X (.inr j)) - 1)

def marked [CharZero F] (j : Coord r.n) :=
  c.path j - b.along (c.X j)

def charge (j : Fin r.w) :=
  c.m * c.divide j - b.along (c.G j)

/-- ArithmeticArcs equations exact. -/
structure Match [CharZero F] : Prop where
  graph (j) : c.graph b j = 0
  marked (j) : c.marked b j = 0
  charge (j) : c.charge b j = 0

end ContactJetData

/-! ## Place reduction -/

variable {I : Type} {u : Ultrafilter I}

structure ContactJetData.Maps (p : Place (UltraGerm u ℂ) F) (c : I → ContactJetData r ℂ) (a : ContactJetData r F) : Prop where
  x (j) : MapsSeq p (fun i => (c i).x j) (a.x j)
  t : MapsSeq p (fun i => (c i).t) a.t
  ℓ (k) : MapsSeq p (fun i => (c i).ℓ k) (a.ℓ k)
  τ : MapsSeq p (fun i => (c i).τ) a.τ
  G (j) : MapsJetSeq p (fun i => (c i).G j) (a.G j)
  m : MapsJetSeq p (fun i => (c i).m) a.m
  path (j) : MapsJetSeq p (fun i => (c i).path j) (a.path j)
  divide (j) : MapsJetSeq p (fun i => (c i).divide j) (a.divide j)

def ArcJet.Maps (p : Place (UltraGerm u ℂ) F) (b : I → ArcJet r ℂ) (w : ArcJet r F) : Prop :=
  ∀ j, MapsJetSeq p (fun i => (b i).W j) (w.W j)

variable {p : Place (UltraGerm u ℂ) F} {b : I → ArcJet r ℂ} {w : ArcJet r F}

lemma ArcJet.Maps.along (h : ArcJet.Maps p b w) {x : I → CoordinateJet r ℂ} {a : CoordinateJet r F}
    (hx : MapsJetSeq p x a) :
    MapsJetSeq p (fun i => (b i).along (x i)) (w.along a) :=
  hx.subst h (fun i => (b i).no_constant) w.no_constant

lemma mono_maps {σ κ : Type*} [Finite σ] {m : ℕ} {x : I → κ → Jet σ m ℂ} {y : κ → Jet σ m F}
    (h : ∀ j, MapsJetSeq p (fun i => x i j) (y j)) (d : κ →₀ ℕ) :
    MapsJetSeq p (fun i => monoEval d (x i)) (monoEval d y) := by
  obtain ⟨X, rfl, rfl⟩ := MapsJetSeq.lift_family h
  simpa only [map_monoEval] using maps_jetResidue p (monoEval d X)

namespace ContactJetData.Maps

variable {c : I → ContactJetData r ℂ} {a : ContactJetData r F} (h : Maps p c a)
include h

lemma X [CharZero F] (j) : MapsJetSeq p (fun i => (c i).X j) (a.X j) :=
  MapsJetSeq.expCoordinate h.τ h.x _ j

lemma T [CharZero F] : MapsJetSeq p (fun i => (c i).T) a.T :=
  MapsJetSeq.expCoordinate h.τ (fun _ => h.t) _ ()

lemma N (arc j) : MapsJetSeq p (fun i => (c i).N arc j) (a.N arc j) := by
  cases arc
  · simp only [N_common]
    exact .zero
  · exact mono_maps h.path j.val

lemma q (arc j) : MapsJetSeq p (fun i => (c i).q arc j) (a.q arc j) :=
  (h.divide j.1).mul (h.N arc j.2)

lemma graph [CharZero F] (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).graph (b i) j) (a.graph w j) :=
  (((hw _).add (.scalar (h.ℓ _))).smul h.τ).sub ((hw.along (h.X _)).sub .one)

lemma marked [CharZero F] (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).marked (b i) j) (a.marked w j) :=
  (h.path j).sub (hw.along (h.X j))

lemma charge (hw : ArcJet.Maps p b w) (j) :
    MapsJetSeq p (fun i => (c i).charge (b i) j) (a.charge w j) :=
  (h.m.mul (h.divide j)).sub (hw.along (h.G j))

end ContactJetData.Maps

/-! ## Formulas on the page -/

namespace InterpolationInput

variable (p : InterpolationInput r) (F : TorusCenters r.n)

lemma vanishing (h : aeval (fun _ => F.t false) p.g = 0) : (p.contactJetData F false).m = 0 := by
  let T (_ : Unit) := centeredParameterJet r (F.t false)
  have e : Jet.constant (aeval T p.g) = aeval (fun j => Jet.constant (T j)) p.g :=
    comp_aeval_apply T (Jet.constant.restrictScalars ℤ) p.g
  have he : Jet.constant (aeval T p.g) = 0 := by
    rw [e]
    simpa only [T, centeredParameterJet, Jet.constant_expCoordinate] using h
  change aeval T p.g ^ r.R = 0
  simpa only [Nat.sub_add_cancel r.R_pos] using Jet.pow_eq_zero he

lemma graph_eq (b : ArcJet r ℂ) (j) :
    (p.contactJetData F true).graph b j =
      (tatePeriod • b.W (.inl j) + algebraMap ℂ _ (Complex.log (F.x true (.inl j)))) -
        (b.along ((p.contactJetData F true).X (.inr j)) - 1) := by
  unfold ContactJetData.graph
  have e : (p.contactJetData F true).τ * (p.contactJetData F true).ℓ (.x (.inl j)) =
      Complex.log (F.x true (.inl j)) :=
    mul_div_cancel₀ _ tatePeriod_ne_zero
  rw [smul_add, ← e, map_mul, ← Algebra.smul_def]
  rfl

lemma along_X (b : ArcJet r ℂ) (j) :
    b.along ((p.contactJetData F true).X j) =
      F.x true j • IsNilpotent.exp (tatePeriod • b.W j) := by
  rw [ContactJetData.X, Jet.algHom_expCoordinate, ArcJet.along, Jet.subst_X]
  rfl

lemma along_G (b : ArcJet r ℂ) (j) :
    b.along ((p.contactJetData F true).G j) =
      aeval (fun k => b.along ((p.contactJetData F true).X k)) (p.f j) :=
  comp_aeval_apply _ (b.along.restrictScalars ℤ) (p.f j)

end InterpolationInput

namespace ContactJetData.Match

variable [CharZero F] {c : ContactJetData r F} {b : ArcJet r F}

lemma N (h : c.Match b) (j) :
    c.N true j = b.along (monoEval j.val c.X) := by
  have e : c.path = fun i => b.along (c.X i) :=
    funext fun i => sub_eq_zero.mp (h.marked i)
  simp only [ContactJetData.N, map_monoEval, e, ↓reduceIte]

lemma q (h : c.Match b) (j) :
    c.m * c.q true j = b.along (c.G j.1 * monoEval j.2.val c.X) := by
  have e : c.m * c.divide j.1 = b.along (c.G j.1) :=
    sub_eq_zero.mp (h.charge j.1)
  rw [ContactJetData.q, ← mul_assoc, e, h.N, map_mul]

end ContactJetData.Match

namespace InterpolationInput
variable (p : InterpolationInput r) (F : TorusCenters r.n)

lemma cue_N (j) :
    (p.contactJetData F true).N true j = aeval (fun _ => (p.contactJetData F true).T) (p.N j) := by
  rw [N, map_monoEval]
  rfl

lemma cue_q (j) :
    (p.contactJetData F true).q true j = aeval (fun _ => (p.contactJetData F true).T) (p.q j) := by
  rw [ContactJetData.q, cue_N, q, map_mul]
  rfl

end InterpolationInput

end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ContactJetReduction
section

/-!
# Reduction of contact jets

Reduction to an active residue produces the jet rank data. Precision bounds on
the polynomial encoding ensure that the reduced jets agree with the prescribed
payloads on the selected coordinates.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open PolyAction LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration Encoding FilteredTestSystem MvPolynomial

variable {r : FilteredTestSystem}

namespace ContactJetData

variable {F : Type} [Field F] [CharZero F]

def jetRankData (a : ContactJetData r F) (arc : Bool) : r.JetRankData F (r.R - 1) where
  X := a.X
  T := a.T
  G := a.G
  m := a.m
  N := a.N arc
  q := a.q arc

lemma Match.story_graph {a : ContactJetData r F} {w : ArcJet r F} (h : a.Match w) :
    (a.jetRankData true).Graph a.τ a.ℓ w.W where
  vanish := w.no_constant
  arc j := by
    rw [map_sub, map_one]
    exact sub_eq_zero.mp (h.graph (r.sel j))
  restrict := h.N
  div := h.q

variable {I : Type} {u : Ultrafilter I} {p : RZ.Place (UltraGerm u ℂ) F}
variable {c : I → ContactJetData r ℂ} {a : ContactJetData r F}

lemma Maps.plan (h : Maps p c a) (arc o k) :
    MapsJetSeq p (fun i => ((c i).jetRankData arc).plan o k) ((a.jetRankData arc).plan o k) := by
  let t (_ : Unit) : ThetaLimit r.n := .t
  rcases k with (⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩|⟨j⟩) | j <;> cases o
  · exact (mono_maps h.X j.val).rename ThetaLimit.x
  · exact MapsJetSeq.zero
  · exact ((h.G j.1).mul (mono_maps h.X j.2.val)).rename ThetaLimit.x
  · exact MapsJetSeq.zero
  · exact (h.T.pow j.val).rename t
  · exact MapsJetSeq.zero
  · exact MapsJetSeq.zero
  · exact (h.T.pow j.val).rename t
  · exact (h.m.mul (h.T.pow j.val)).rename t
  · exact (h.T.pow j.val).neg.rename t
  · exact (h.N arc j).rename t
  · exact MapsJetSeq.zero
  · exact MapsJetSeq.zero
  · exact (h.q arc j).rename t
  · exact (mono_maps (fun l => ((h.X (.inr (r.sel l))).sub .one).neg) j.val).rename ThetaLimit.x
  · exact MapsJetSeq.zero

end ContactJetData

namespace InterpolationInput

variable (p : InterpolationInput r) (F : TorusCenters r.n) (arc : Bool)

private lemma read_x (f : MvPolynomial (Coord r.n) ℚ) :
    (readout r.R (F.q arc true arc)) (rename some f) = Jet.rename ThetaLimit.x (aeval ((p.contactJetData F arc)).X f) := by
  rw [readout, aeval_rename]
  refine Eq.trans ?_
    (comp_aeval_apply ((p.contactJetData F arc)).X ((Jet.rename ThetaLimit.x).restrictScalars ℚ) f).symm
  refine congrArg (fun x => aeval x f) (funext fun j => ?_)
  exact (Jet.rename_expCoordinate ThetaLimit.x tatePeriod (F.q arc true arc) j).symm

private lemma read_t (f : MvPolynomial Unit ℚ) :
    (readout r.R (F.q arc true arc)) (rename (fun _ => none) f) = (Jet.rename (fun _ => ThetaLimit.t (n := r.n))) (aeval (fun _ => ((p.contactJetData F arc)).T) f) := by
  rw [readout, aeval_rename]
  refine Eq.trans ?_ (comp_aeval_apply (fun _ => ((p.contactJetData F arc)).T) (((Jet.rename (fun _ => ThetaLimit.t (n := r.n)))).restrictScalars ℚ) f).symm
  refine congrArg (fun x => aeval x f) (funext fun j => ?_)
  exact (Jet.rename_expCoordinate (fun _ => ThetaLimit.t) tatePeriod (F.q arc true arc) j).symm

private lemma read_X : (readout r.R (F.q arc true arc)) (X none) = (Jet.rename (fun _ => ThetaLimit.t (n := r.n))) ((p.contactJetData F arc)).T := by
  simpa only [rename_X, aeval_X] using p.read_t F arc (X ())

private lemma extra_tag (t : r.Tag) :
    r.encodingShape.extra (.inl t) = Tag.extra r t := rfl

lemma plan_eq (o k) :
    (((p.contactJetData F arc)).jetRankData arc).plan o k =
      if r.encodingShape.extra k ≤ arc then (readout r.R (F.q arc true arc)) (p.jetPolynomials o k) else 0 := by
  have g (j) : ((p.contactJetData F arc)).G j = aeval ((p.contactJetData F arc)).X (p.f j) := rfl
  have m : ((p.contactJetData F arc)).m = aeval (fun _ => ((p.contactJetData F arc)).T) p.g ^ r.R := rfl
  rcases k with t | j
  case' inl => rw [extra_tag]; cases t <;> cases o
  case' inr => rw [PolylogEncodingShape.extra_inr]; cases o
  all_goals
    simp only [JetRankData.plan, jetPolynomials, g, m, ContactJetData.jetRankData, Tag.extra, ite_self,
      Bool.false_le, ↓reduceIte, Bool.false_eq_true,
      p.read_x, p.read_t, p.read_X, map_zero, map_pow, map_mul, map_neg, map_monoEval,
      map_sub, map_one, aeval_X, ← algebraMap_int_eq, aeval_map_algebraMap]
  all_goals cases arc <;> simp [ContactJetData.N_common, ContactJetData.q_common, cue_N, cue_q]

end InterpolationInput
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ApproximationData
section

/-!
# Archimedean approximation for polynomial contact

Uniform bounds on the approximate polynomial arc ensure that it induces exact
contact jets after reduction. In the common specialization the coordinate and
parameter values are units, while in the arc specialization the polynomial
identities hold exactly.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open Filter LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Calibration MvPolynomial
open scoped OAI.RingTheory.JetNorm

variable {I : Type}

structure DiagramScale (r : FilteredTestSystem) (c : GrowthScale I) where
  page : I → InterpolationInput r
  torusCenters : I → TorusCenters r.n
  economy : ∃ D, InterpolationInput.ScoreSystem c D page
  x (j) : SubpowerUnit c (fun i => (torusCenters i).x false j)
  t : SubpowerUnit c (fun i => (torusCenters i).t false)
  t_rate (arc : Bool) : c.ExpRate (fun i => (torusCenters i).t arc) 0
  ℓ_rate (arc : Bool) (k) : c.ExpRate (fun i => (torusCenters i).ℓ arc true arc k) 0
  root (i) : aeval (fun _ => (torusCenters i).t false) (page i).g = 0
  near : ∀ᶠ i in c.U, ∃ b : ArcJet r ℂ,
    ArithmeticArcs.Near (Real.exp (c.k i)) (Real.exp (-(c.k i ^ (1 + c.a / 10)))) r.R
      (page i).f (page i).g (page i).path (page i).divide
      ((torusCenters i).x true) (centeredParameterJet r ((torusCenters i).t true)) b.W

variable {c : GrowthScale I} {s : ℝ} {ρ : LogScale c.U}

namespace ResidueScale

variable (hr : ResidueScale c s ρ) {d : ℝ}
include hr

lemma scalar (hd : d < s) {z : I → ℂ} (hz : c.ExpRate z d) :
    ∃ a, MapsSeq (moderatePlace ρ) z a :=
  MapsSeq.of_mem (hr.dom_rate hd hz)

variable {σ : Type*} [Finite σ] {m : ℕ} {x : I → Jet σ m ℂ}

lemma jet (hd : d < s) (hx : c.ExpRate x d) : ∃ a, MapsJetSeq (moderatePlace ρ) x a :=
  MapsJetSeq.of_mem fun d =>
    hr.dom_rate hd (hx.of_norm_le (.of_forall fun i => Jet.norm_coeff_le d (x i)))

lemma negligible {a : Jet σ m (ModerateResidueField ρ)}
    (hx : MapsJetSeq (moderatePlace ρ) x a) (hd : 1 < d)
    (ht : ∀ᶠ i in c.U, ‖x i‖ ≤ Real.exp (-(c.k i ^ d))) : a = 0 := by
  apply hx.unique
  intro j
  rw [map_zero]
  exact hr.maps_zero hd (ht.mono fun i hi => (Jet.norm_coeff_le j (x i)).trans hi)

end ResidueScale

namespace DiagramScale

variable {r : FilteredTestSystem} (v : DiagramScale r c)

def contactJetData (arc : Bool) (i : I) : ContactJetData r ℂ := (v.page i).contactJetData (v.torusCenters i) arc

lemma x_rate (arc : Bool) (j) : c.ExpRate (fun i => (v.torusCenters i).x arc j) 0 := by
  cases arc
  · exact (v.x j).rate
  · refine (c.expRate_const 2 le_rfl).of_bound ?_
    filter_upwards [v.near] with i hi
    obtain ⟨_, h⟩ := hi
    exact h.point j

lemma swellX_rate (arc : Bool) (j) : c.ExpRate (fun i => centeredCoordinateJet r ((v.torusCenters i).x arc) j) 0 :=
  ((v.x_rate arc j).norm.mul (c.expRate_const _ le_rfl)).of_bound
    (.of_forall fun _ => Jet.norm_expCoordinate_le ..)

-- Extra Unit index to pass directly as a variables bound.
lemma swellT_rate (arc : Bool) (j : Unit) :
    c.ExpRate (fun i => centeredParameterJet r ((v.torusCenters i).t arc)) 0 :=
  ((v.t_rate arc).norm.mul (c.expRate_const _ le_rfl)).of_bound
    (.of_forall fun i => Jet.norm_expCoordinate_le _ tatePeriod (fun _ => (v.torusCenters i).t arc) j)

private lemma jet_int {σ : Type*} [Finite σ] {m : ℕ} (z : ℤ) :
    ‖algebraMap ℤ (Jet σ m ℂ) z‖ ≤ ‖z‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ ℂ _, Jet.norm_algebraMap, eq_intCast, Complex.norm_intCast]
  exact le_rfl

lemma G_rate (arc : Bool) (j) : c.ExpRate (fun i => (v.contactJetData arc i).G j) 0 := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [zero_add] using (h.f j).aeval jet_int (v.swellX_rate arc) le_rfl (by simp)

lemma m_rate (arc : Bool) : c.ExpRate (fun i => (v.contactJetData arc i).m) 0 := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  apply GrowthScale.ExpRate.pow _ le_rfl
  simpa only [zero_add] using h.g.aeval jet_int (v.swellT_rate arc) le_rfl (by simp)

lemma path_rate (arc : Bool) (j) :
    c.ExpRate (fun i => (v.contactJetData arc i).path j) (1 - c.a / 2) := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [add_zero] using (h.path j).plot.aeval
    (fun a => (norm_algebraMap' _ a).le) (v.swellT_rate arc) le_rfl
    (by linarith only [c.a_lt])

lemma divide_rate (arc : Bool) (j) :
    c.ExpRate (fun i => (v.contactJetData arc i).divide j) (1 - c.a / 2) := by
  obtain ⟨D, h⟩ := v.economy
  unfold contactJetData InterpolationInput.contactJetData
  simpa only [add_zero] using (h.divide j).plot.aeval
    (fun a => (norm_algebraMap' _ a).le) (v.swellT_rate arc) le_rfl
    (by linarith only [c.a_lt])

lemma reduce (hr : ResidueScale c s ρ) (arc : Bool) :
    ∃ a, ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a := by
  choose x hx using fun j => hr.scalar hr.pos (v.x_rate arc j)
  obtain ⟨t, ht⟩ := hr.scalar hr.pos (v.t_rate arc)
  choose ℓ hℓ using fun k => hr.scalar hr.pos (v.ℓ_rate arc k)
  obtain ⟨τ, hτ⟩ := hr.scalar hr.pos (c.expRate_const tatePeriod le_rfl)
  choose G hG using fun j => hr.jet hr.pos (v.G_rate arc j)
  obtain ⟨m, hm⟩ := hr.jet hr.pos (v.m_rate arc)
  choose path hp using fun j => hr.jet hr.margin (v.path_rate arc j)
  choose div hd using fun j => hr.jet hr.margin (v.divide_rate arc j)
  exact ⟨⟨x, t, ℓ, τ, G, m, path, div⟩, hx, ht, hℓ, hτ, hG, hm, hp, hd⟩

variable {a : ContactJetData r (ModerateResidueField ρ)}

lemma τ_ne {arc : Bool} (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a) : a.τ ≠ 0 := by
  rw [ha.τ.unique (maps_moderateConstant ρ tatePeriod)]
  exact (map_ne_zero _).mpr tatePeriod_ne_zero

lemma x_ne (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) (j) : a.x j ≠ 0 :=
  (v.x j).nonzero hr (ha.x j)

lemma t_ne (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) : a.t ≠ 0 :=
  v.t.nonzero hr ha.t

lemma m_eq (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData false) a) : a.m = 0 :=
  ha.m.unique (MapsJetSeq.zero.congr (.of_forall fun i =>
    ((v.page i).vanishing (v.torusCenters i) (v.root i)).symm))

private lemma along_X_moved (i : I) (b : ArcJet r ℂ) (j) :
    b.along (((v.page i).contactJetData (v.torusCenters i) true).X j) = ArithmeticArcs.moved ((v.torusCenters i).x true) b.W j := by
  rw [InterpolationInput.along_X, ArithmeticArcs.moved, ArithmeticArcs.exp_of_nil]
  exact Jet.isNilpotent (by simp [b.no_constant])

lemma matching (hr : ResidueScale c s ρ) (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData true) a) :
    ∃ w, a.Match w := by
  obtain ⟨b, hb⟩ := v.near.choice
  have hW (j) : c.ExpRate (fun i => (b i).W j) 0 :=
    (c.expRate_const _ le_rfl).of_bound (hb.mono fun _ hi => hi.increment j)
  choose W hw using fun j => hr.jet hr.pos (hW j)
  have hc (j) : Jet.constant (W j) = 0 := by
    apply (hw j).constant.unique
    simp only [ArcJet.no_constant]
    exact MapsSeq.zero _
  let w : ArcJet r (ModerateResidueField ρ) := ⟨W, hc⟩
  have hm : ArcJet.Maps (moderatePlace ρ) b w := hw
  have hd : 1 < 1 + c.a / 10 := by linarith only [c.a_pos]
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    apply hr.negligible (ha.graph hm j) hd
    filter_upwards [hb] with i hi
    rw [contactJetData, InterpolationInput.graph_eq, along_X_moved]
    exact hi.graph j
  · intro j
    apply hr.negligible (ha.marked hm j) hd
    filter_upwards [hb] with i hi
    rw [contactJetData, ContactJetData.marked, along_X_moved]
    exact hi.marked j
  · intro j
    apply hr.negligible (ha.charge hm j) hd
    filter_upwards [hb] with i hi
    simp only [contactJetData, ContactJetData.charge, InterpolationInput.along_G, along_X_moved]
    exact hi.charge j

end DiagramScale
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates.ResidueCoordinates
section

/-!
# Coordinates over the active and dormant residues

The same bounded polynomial lifts can be reduced in two ways. In the active
residue, the coefficients agree with the prescribed jets. In the dormant residue,
the lifts reduce to zero.
-/

noncomputable section
open OAI.RingTheory

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates
open LocalJets OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Encoding Filter

variable {r : FilteredTestSystem} {I : Type} {c : GrowthScale I}

structure ResidueRealization (v : DiagramScale r c) (s : ℝ) where
  mem : s ∈ c.interval
  L : Bool → I → r.shape.Lifts ℂ
  low (arc i) : r.shape.Low (L arc i)
  effect (arc) : ∀ᶠ i in c.U,
    JetErrorBound (c.k i) c.a s r.encodingShape (L arc i) ((v.torusCenters i).q arc true arc) arc (v.page i).jetPolynomials

abbrev DiagramScale.amplitude (v : DiagramScale r c) (arc : Bool) (i : I) :=
  commonMultiplierJet r.R ((v.torusCenters i).q arc true arc)

namespace ResidueRealization

variable {v : DiagramScale r c} {s : ℝ} (S : ResidueRealization v s) {ρ : LogScale c.U}

/-- Actual frame coordinates. -/
def coor (arc : Bool) : Matrix r.Wire r.Wire (UltraGerm c.U ℂ) :=
  matrixGerm c.U (fun i => (r.shape.model (v.contactJetData arc i).ℓ (S.L arc i))⁻¹.val)

/-! ## Dormant -/

lemma reduce_zero (hρ : ∀ i, ρ.height i = c.k i ^ s) (arc : Bool) :
    ModelReducesTo (subexponentialPlace ρ) (S.L arc) 0 := by
  refine ModelReducesTo.zero fun o k m => (subexponentialPlace_maps_zero _).mpr ?_
  rw [ρ.low_seqGerm]
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [S.effect arc] with i hi
  rw [hρ]
  convert hi.small o k m using 2
  ring

lemma dormant (hρ : ∀ i, ρ.height i = c.k i ^ s) (arc : Bool) :
    ∃ ℓ, MapsMat (subexponentialPlace ρ) (S.coor arc) (r.shape.model ℓ 0)⁻¹.val := by
  have hr := ResidueScale.bottom S.mem hρ
  choose ℓ hℓ using fun k =>
    MapsSeq.of_mem ((mem_subexponentialPlace _).mpr ((v.ℓ_rate arc k).toSub hr.hi hr.pos))
  exact ⟨ℓ, (S.reduce_zero hρ arc).coor (S.low arc) hℓ⟩

/-! ## Active -/

variable (hr : ResidueScale c s ρ)
include hr

private lemma dom_unit {z : I → ℂ} (hz : ∀ᶠ i in c.U, ‖z i‖ ≤ 1) :
    seqGerm c.U z ∈ (moderatePlace ρ).dom :=
  hr.dom_rate hr.pos ((c.expRate_const _ le_rfl).of_bound hz)

lemma reduce_lifts (arc : Bool) : ∃ h, ModelReducesTo (moderatePlace ρ) (S.L arc) h := by
  refine ModelReducesTo.exists_of_mem (S.low arc) (fun o k m => dom_unit hr ?_)
  filter_upwards [S.effect arc] with i hi
  refine (hi.small o k m).trans (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (div_nonneg (Real.rpow_nonneg (c.k_pos i).le _) (by norm_num))

include S in
lemma reduce_amp (arc : Bool) :
    ∃ A, MapsJetSeq (moderatePlace ρ) (v.amplitude arc) A ∧ Jet.constant A ≠ 0 := by
  obtain ⟨A, hA⟩ : ∃ A, MapsJetSeq (moderatePlace ρ) (v.amplitude arc) A :=
    MapsJetSeq.of_mem (fun d => dom_unit hr ((S.effect arc).mono fun _ hi => hi.multiplier_coeff_le d))
  exact ⟨A, hA, hr.ne_zero hA.constant (by norm_num : (0:ℝ) < 3)
    ((S.effect arc).mono fun _ hi => hi.multiplier_constant_norm_ge)⟩

omit hr in
lemma error (arc : Bool) (o : Bool) (k : r.shape.In) (d : ThetaLimit r.n →₀ ℕ)
    (hd : d.degree < r.shape.level k) :
    ∀ᶠ i in c.U,
      ‖(S.L arc i o k).coeff d -
        Jet.coeff d (((v.contactJetData arc i).τ⁻¹ ^ r.shape.level k) •
          (v.amplitude arc i * ((v.contactJetData arc i).jetRankData arc).plan o k))‖ ≤
        Real.exp (-(c.k i ^ (1 + c.a / 16))) := by
  filter_upwards [S.effect arc] with i hi
  have h := hi.error o k d hd
  rw [DiagramScale.contactJetData, InterpolationInput.plan_eq]
  by_cases hek : r.encodingShape.extra k ≤ arc
  · rw [ite_eq_left hek] at h ⊢
    exact h
  · rw [ite_eq_right hek] at h ⊢
    rw [mul_zero, smul_zero, map_zero]
    exact h

lemma active {arc : Bool} {a : ContactJetData r (ModerateResidueField ρ)}
    (ha : ContactJetData.Maps (moderatePlace ρ) (v.contactJetData arc) a) :
    ∃ h A,
      MapsMat (moderatePlace ρ) (S.coor arc) (r.shape.model a.ℓ h)⁻¹.val ∧
      r.shape.Low h ∧
      (a.jetRankData arc).LiftAgreement a.τ A h ∧
      Jet.constant A ≠ 0 := by
  obtain ⟨h, hh⟩ := S.reduce_lifts hr arc
  obtain ⟨A, hA, hne⟩ := S.reduce_amp hr arc
  refine ⟨h, A, hh.coor (S.low arc) ha.ℓ, hh.low (S.low arc), ?_, hne⟩
  intro o k d hd
  have ht := (ha.τ.inv (v.τ_ne ha)).pow (r.shape.level k)
  have hm := (hA.mul (ha.plan arc o k)).smul ht d
  apply (hh o k d).unique
  have hgap : 1 < 1 + c.a / 16 := by linarith only [c.a_pos]
  exact hm.of_distance (hr.maps_zero hgap (S.error arc o k d hd))

end ResidueRealization
end OAI.NumberTheory.Transcendence.PadicSchanuel.RankEstimates

end
end
