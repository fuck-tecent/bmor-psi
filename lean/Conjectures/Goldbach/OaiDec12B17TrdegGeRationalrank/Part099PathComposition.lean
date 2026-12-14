import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part038CauchyBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part042MeasurementScales
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part043ReturnTests
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part052HeightBudget
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part084MeasurementComparison
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part088SimultaneousMarkings
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part093TransvectionReturns

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.FrameCompatibility
section

/-!
# Comparison with Fourier frame transport

A family of step transports agrees with the Fourier frame change if their
matrices agree at the masked logarithms of the source and target markings.
For each allowed step the equality holds eventually in both sampling
ultrafilters.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths
open OAI.NumberTheory.Transcendence.Schanuel Filter
open OAI.NumberTheory.Transcendence.Schanuel.Calibration (cloud)

variable {p L : ℕ} [Fact p.Prime] [Fact L.Prime] [StateSpace.Facts] {j : CalibrationProblem p}
  {s : MeasurementStage j}
variable {sh : Polylogarithm.Shape} {v : PermutationRepresentation s L sh} {w : WidthProfile}

def TransportFamily.MatchesFrames (g : TransportFamily v w)
    (V W : sh.Q) (code : ℕ → PathStep sh.Q → sh.Code)
    (logs : Bool → s.f.I → ℕ → sh.Q → ℂ) : Prop :=
  ∀ arc e, PathStep.Allowed arc e → ∀ᶠ i in s.f.V, ∀ᶠ b in cloud,
    evalGL b (g.leg arc i e) =
      FourierFrames.torusTransport (code (s.f.n i) e) (e.dir V W)
        (w.width (s.f.n i) b) (v.act (s.f.n i) b)
        (mask (e.src V) (logs arc i b)) (mask (e.dst V W) (logs arc i b))

end OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.GeometricApproximation
section

/-!
# Monodromy and geometric approximation

Transport the split Tate state along the path. The final comparison preserves the
measurements invariant under the indicated monodromy.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit TorusPaths MatrixModels Matrix OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts]

namespace ModelComparison
section
variable {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}

/-- Geometric word view. -/
abbrev view (s : MeasurementStage j) (L : ℕ) (sh : Polylogarithm.Shape) : PermutationRepresentation s L sh where
  X := s.words sh.Wire
  act m b :=
    { toFun := fun g => Equiv.arrowCongr (.refl _) (fly g)
      map_one' := by rw [map_one]; rfl
      map_mul' := by intros; rw [map_mul]; rfl }

variable {s : MeasurementStage j} {L : ℕ} {sh : Polylogarithm.Shape} (b : MeasurementData s) (w : WidthProfile)

/-- Attach cold modes. -/
abbrev coach (X : Rack) (y : b.Strip X) : b.Strip (w.rack.prod X) :=
  fun i => (Wiring.pack (StateLimit.cold (b.engine i) (w.rack.post _ _)) (y i))

lemma run_turn (y : b.Strip (s.words sh.Wire)) (i g) :
    run ((view s L sh).toEndomorphisms w i g) (coach b w _ y i) =
      (Wiring.pack (StateLimit.cold (b.engine i) (w.rack.post _ _))
      (run (MeasurementData.rename (s.wordsBase sh.Wire) (s.wordsBase sh.Wire) _ _ (fly g)) (y i))) := by
  rw [PermutationRepresentation.toEndomorphisms_eq_parallel, coach, run_par, run_id]
  rfl

end

open Filter Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

variable [Fact L.Prime]
variable {s : MeasurementStage (P.job d.d)}

/-- Monodromy invariance at the last switch. -/
def Fixed (g : TwoStageEncoding B d) (x : Register s.batch s.band d.shape.Wire) : Prop :=
  ∀ h : ∀ i, GL d.shape.Wire (R L (s.band i)),
    (∀ᶠ i in s.f.V, h i ∈ d.shape.returns (g.code (s.f.n i) true) .w _) →
    LimitState.relabel (fun i => fly (h i)) x = x

variable [Recenter.Laws]

structure MonodromyApproximation (b : MeasurementData s) (g : TwoStageEncoding B d) (E : ℕ)
    (F : Sprite g.preset s) {w : WidthProfile} (y : TransportFamily (view s L d.shape) w) (U ε : ℝ) : Prop where
  thin : w.ScaleBounded (P.job d.d)
  sized : (P.job d.d).plan.Sized w.rack
  carries (arc) :
    ∀ z, b.Records (s.wordsBase _) (KummerComparison.geometricTateProfile s (d.shape.weight E) d.shape.grade) z →
    ∀ z', b.Records (s.wordsBase _) (s.m.x (g.profile E F arc)) z' →
      ∀ᶠ i in s.f.V, dist (run (y.total arc i) (coach b w _ z i)) (coach b w _ z' i) ≤ ε
  still : ∀ x, Fixed g x →
    ∀ z, b.RecordsWithin (s.wordsBase _) U x z →
      ∀ᶠ i in s.f.V, dist (run (y.last i) (coach b w _ z i)) (coach b w _ z i) ≤ ε

end ModelComparison
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.ScaledFlags
section

/-!
# Weight rescaling of polynomial flags

A diagonal rescaling with weights depending on the grade and the disc exponent suppresses the
off-diagonal entries and yields horizontal estimates for returns.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction
open OAI.NumberTheory.Transcendence.Schanuel
  OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
  OAI.NumberTheory.Transcendence.Schanuel.Growth
open Polylogarithm MatrixModels Matrix Filter Metric Topology

variable {p : ℕ} [Fact p.Prime] [StateSpace.Facts] {j : CalibrationProblem p}

abbrev height (s : MeasurementStage j) (i : s.f.I) : ℝ :=
  s.clock.k i ^ 5

lemma height_grows (s : MeasurementStage j) :
    Tendsto (height s) s.f.V atTop :=
  (tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp s.clock.grows

structure Gauge (s : MeasurementStage j) (sh : Shape) where
  /-- MarkedDisk exponent -/
  D : ℕ
  room : 5*D + 10*sh.R ≤ s.N

namespace Gauge

variable {s : MeasurementStage j} {sh : Shape} (g : Gauge s sh)

abbrev E := 5*g.D
abbrev wt := sh.weight g.E

lemma wt_le (w) : g.wt w ≤ s.N :=
  (sh.weight_le g.E w).trans g.room

include g in
lemma gr_le (w) : sh.grade w ≤ s.N :=
  (sh.grade_le_weight g.E w).trans (g.wt_le w)

abbrev profile (u : s.f.I → GL sh.Wire ℂ) :=
  sh.series g.E s.f.V u

open OAI.Analysis

abbrev read (u : s.f.I → GL sh.Wire ℂ) : Register s.batch s.band sh.Wire :=
  s.m.x (g.profile u)

def Fitted (u : s.f.I → GL sh.Wire ℂ) : Prop :=
  ∀ᶠ i in s.f.V, sh.GradedGLBounds (height s i) g.D (u i)

private def base (s : MeasurementStage j) (i : s.f.I) : ℂˣ :=
  Units.mk0 (s.clock.k i) (Complex.ofReal_ne_zero.mpr (s.clock.k_pos i).ne')

private def beams (i : s.f.I) : GL sh.Wire ℂ :=
  beam g.wt (base s i)

private def clad (i : s.f.I) (u : GL sh.Wire ℂ) : GL sh.Wire ℂ :=
  (g.beams i)⁻¹ * u * g.beams i

private lemma clad_formula i u v w :
    (g.clad i u).val v w =
      (s.clock.k i : ℂ)⁻¹ ^ g.wt v * u.val v w * (s.clock.k i : ℂ) ^ g.wt w := by
  unfold clad beams
  rw [← map_inv, Units.val_mul, Units.val_mul, beam_val, beam_val, mul_diagonal, diagonal_mul,
    Units.val_inv_eq_inv_val]
  rfl

private lemma same_gap {v w} (h : v.isLeft = w.isLeft) (lt : sh.grade w < sh.grade v) :
    2 + 5 * (sh.grade v - sh.grade w) + g.wt w + 1 ≤ g.wt v := by
  rcases v with _ | _ <;> rcases w with _ | _ <;> try contradiction
  · unfold wt
    rw [Shape.weight_inl, Shape.weight_inl]
    omega
  · unfold wt
    rw [Shape.weight_inr, Shape.weight_inr]
    omega

private lemma suppress {k : ℝ} (hk : 1 ≤ k) {a : Matrix sh.Wire sh.Wire ℂ}
    (ha : sh.GradedBounds (k^5) g.D a) {v w} (hne : v ≠ w) :
    ‖a v w‖ * k ^ g.wt w * k ≤ k ^ g.wt v := by
  have hk' : 0 < k := one_pos.trans_le hk
  rcases eq_or_ne (a v w) 0 with h | h
  · rw [h, norm_zero, zero_mul, zero_mul]
    positivity
  have lt := ha.raises hne h
  have step {d : ℕ} (hs : ‖a v w‖ ≤ k ^ d) (gap : d + g.wt w + 1 ≤ g.wt v) :
      ‖a v w‖ * k ^ g.wt w * k ≤ k ^ g.wt v := by
    refine le_trans ?_ (pow_le_pow_right₀ hk gap)
    rw [pow_succ, pow_add]
    gcongr
  by_cases hv : v.isLeft = w.isLeft
  · apply step _ (g.same_gap hv lt)
    refine (ha.same _ _ hv).trans ?_
    rw [pow_add, pow_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity),
      ← pow_mul, ← pow_mul]
    exact (Real.log_le_self (by positivity)).trans (pow_le_pow_right₀ hk (by decide))
  · apply step (d := g.E) ((ha.bound v w).trans_eq (pow_mul _ 5 g.D).symm)
    rcases v with _ | _ <;> rcases w with _ | _ <;> try contradiction
    · unfold wt
      rw [Shape.weight_inl, Shape.weight_inr]
      omega
    · exact (h (ha.bot ..)).elim

private lemma clad_small {i u} (hu : sh.GradedBounds (height s i) g.D u.val) (v w) :
    dist ((g.clad i u).val v w) ((1 : Matrix sh.Wire sh.Wire ℂ) v w) ≤
      (s.clock.k i)⁻¹ := by
  rw [clad_formula]
  have pos := s.clock.k_pos i
  rcases eq_or_ne v w with rfl | hne
  · rw [hu.diag v, one_apply_eq, mul_one, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr pos.ne')), dist_self]
    positivity
  rw [one_apply_ne hne, dist_zero_right, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, inv_pow, mul_assoc,
    inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ pos]
  exact g.suppress (s.clock.one_lt_k i).le hu hne

variable {u v : s.f.I → GL sh.Wire ℂ}

open scoped Matrix.Norms.Operator

private lemma clad_tendsto (hu : g.Fitted u) :
    Tendsto (fun i => (g.clad i (u i)).val) s.f.V (𝓝 1) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (s.clock.grows.inv_tendsto_atTop)
  exact hu.mono fun i hi => g.clad_small hi.val a b

private lemma horizontal_beam {I : Type} [Fintype I] [DecidableEq I] (w : I → ℕ)
    (u : ℂˣ) (deg : I → ℤ) {f : ℂ → GL I ℂ}
    (h : Interpolation.Horizontal deg (fun z => (f z).val)) :
    Interpolation.Horizontal deg (fun z => ((beam w u)⁻¹ * f z * beam w u).val) := by
  let a := beam w u
  let b := a⁻¹
  let F := fun z => (f z).val
  have hm : AnalyticOnNhd ℂ (fun z => b.val * F z) (closedBall 0 1) :=
    analyticOnNhd_const.mul h.hol
  refine ⟨hm.mul analyticOnNhd_const, fun z hz => ?_⟩
  change ShiftHomog deg deg 1
    ((b.val * F z * a.val)⁻¹ * deriv (fun t => b.val * F t * a.val) z)
  have e : deriv (fun t => b.val * F t) z = b.val * deriv F z :=
    deriv_const_mul _ (h.hol z hz).differentiableAt
  have de : deriv (fun t => b.val * F t * a.val) z =
      deriv (fun t => b.val * F t) z * a.val :=
    deriv_mul_const (hm z hz).differentiableAt a.val
  rw [de, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  rw [← Matrix.coe_units_inv a, ← Matrix.coe_units_inv b, Matrix.mul_assoc,
    Matrix.mul_assoc]
  rw [Matrix.mul_assoc b.val, ← Matrix.mul_assoc b⁻¹.val, Units.inv_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (F z)⁻¹]
  intro c d hd
  have hd' : ((F z)⁻¹ * deriv F z) c d = 0 := h.step z hz hd
  unfold a
  rw [← map_inv, beam_val, beam_val, diagonal_mul, mul_diagonal, hd', zero_mul, mul_zero]

private lemma clad_horizontal (i) {f : ℂ → GL sh.Wire ℂ}
    (h : Interpolation.Horizontal ((fun w => (sh.grade w : ℤ))) (fun z => (f z).val)) :
    Interpolation.Horizontal ((fun w => (sh.grade w : ℤ))) (fun z => (g.clad i (f z)).val) := by
  exact horizontal_beam g.wt (base s i) _ (f := f) h

private lemma clad_dress (u : s.f.I → GL sh.Wire ℂ) :
    s.K.dial.dress g.wt (linearGerm s.f.V u) =
      linearGerm s.f.V (fun i => g.clad i (u i)) := by
  have hD : linearGerm s.f.V g.beams = s.K.dial.D g.wt := by
    have e : unitGerm s.f.V (base s) = s.K.dial.base := Units.ext rfl
    unfold beams
    rw [linearGerm_beam, e]
    rfl
  unfold clad
  rw [linearGerm_mul, linearGerm_mul, linearGerm_inv, hD]
  rfl

lemma lit {f : s.f.I → ℂ → GL sh.Wire ℂ}
    (h : ∀ᶠ i in s.f.V, Interpolation.Horizontal ((fun w => (sh.grade w : ℤ))) (fun z => (f i z).val))
    (t : ∀ᶠ i in s.f.V, ∀ z ∈ closedBall (0 : ℂ) 1, sh.GradedGLBounds (height s i) g.D (f i z)) :
    Interpolable s.K.tall s.S s.N
      (fun z => g.profile (fun i => f i (z i))) := by
  have tiny : Interpolation.ShrinkingDisk s.f.V ((fun w => (sh.grade w : ℤ))) (fun i z => (g.clad i (f i z)).val) := by
    refine ⟨h.mono fun i hi => g.clad_horizontal i hi, fun ε hε => ?_⟩
    apply MeasurementData.uniform_map
    intro z hz
    have fit : g.Fitted (fun i => f i (z i)) := by
      filter_upwards [t, hz] with i hi hz using hi _ hz
    exact (tendsto_iff_norm_sub_tendsto_zero.mp (g.clad_tendsto fit)).eventually
      (ge_mem_nhds hε)
  let breeze : HorizontalDisc s.f.V sh.Wire := ⟨sh.grade, fun i z => g.clad i (f i z), tiny⟩
  refine Interpolable.swing (d := s.K.dial) ?_ _
  exact MovingFlags.coincidentProfile_interpolable s.m.midscale g.wt_le g.gr_le _
    breeze rfl 1 .one (fun z => (g.clad_dress _).trans (one_mul _).symm)

lemma tame (hu : g.Fitted u) :
    (g.profile u).ScaledTame s.K.tall s.S s.N := by
  refine (g.lit (f := fun i _ => u i) ?_ (hu.mono fun _ hi _ _ => hi)).tame (still _)
  refine .of_forall fun i => ⟨analyticOnNhd_const, fun z _ => ?_⟩
  erw [deriv_const z (u i).val, Matrix.mul_zero]
  exact ShiftHomog.zero

lemma band (hu : g.Fitted u) : (g.read u).Band 0 1 :=
  s.m.bandDial (g.tame hu)

lemma length_eq (hu : g.Fitted u) (hv : g.Fitted v) :
    (g.read u).length = (g.read v).length :=
  (s.m.lengthDial (g.tame hu)).trans (s.m.lengthDial (g.tame hv)).symm

lemma same {b : ℝ} (hb : 1 < b) (hu : g.Fitted u) (hv : g.Fitted v)
    (h : ∀ᶠ i in s.f.V, sh.Close (s.clock.k i ^ b) (u i) (v i)) :
    g.read u = g.read v := by
  refine LimitState.eq_of_length_le
    (s.m.leDial (g.tame hu) (g.tame hv) ?_) (g.length_eq hu hv).ge
  refine MovingFlags.coincidentProfile_arrow s.m.midscale (g.tame hu).dorm (g.tame hv).dorm ?_
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  intro a d
  apply (s.K.tiny_seqGerm (fun i => (u i).val a d - (v i).val a d)).mpr
  intro c _
  have grow := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp s.clock.grows
  filter_upwards [h, grow.eventually (eventually_ge_atTop c)] with i hi hc
  rw [← dist_eq_norm_sub]
  refine (hi a d).trans (Real.exp_le_exp.mpr ?_)
  rw [neg_mul, neg_le_neg_iff]
  apply (le_div_iff₀ (s.clock.k_pos i)).mp
  rw [← Real.rpow_sub_one (s.clock.k_pos i).ne']
  exact hc

lemma coincide (hu : g.Fitted u) (hv : g.Fitted v)
    (h : ∀ᶠ i in s.f.V, sh.Close (height s i) (u i) (v i)) : g.read u = g.read v :=
  g.same (b := 5) (by norm_num) hu hv (h.mono fun i hi => by
    rw [Real.rpow_ofNat]; exact hi)

variable {L : ℕ} [Fact L.Prime] [HasMatrixPermutationModels]

lemma turned (hu : g.Fitted u) (hv : g.Fitted v)
    (M : s.f.I → GL sh.Wire ℤ)
    (jump : ∀ i, GL sh.Wire (MatrixModels.R L (s.band i)))
    (h : ∀ᶠ i in s.f.V,
      GeneralLinearGroup.map (Int.castRingHom _) (M i) = jump i ∧
      v i = GeneralLinearGroup.map (Int.castRingHom ℂ) (M i) * u i) :
    g.read v = LimitState.relabel (fun i => fly (jump i)) (g.read u) := by
  let m (i) := (M i).val
  have he : (matrixGerm s.f.V m).map (glow s.f.V) =
      matrixGerm s.f.V (fun i => (m i).map (Int.castRingHom ℂ)) := rfl
  have e : (matrixGerm s.f.V m).map (glow s.f.V) * (linearGerm s.f.V u).val =
      (linearGerm s.f.V v).val := by
    rw [he, linearGerm_val, linearGerm_val, ← matrixGerm_mul]
    refine matrixGerm_congr (h.mono fun i hi => ?_)
    exact congrArg Units.val hi.2.symm
  have arrow := MovingFlags.coincidentProfile_arrow (k := sh.grade) (M := matrixGerm s.f.V m)
    (g := linearGerm s.f.V u) (h := linearGerm s.f.V v)
    s.m.midscale (g.tame hu).dorm (g.tame hv).dorm
    (by rw [e, sub_self]; exact .zero)
  refine (s.mirrorWidth.relabel_fly_eq_of_length jump ?_ (g.length_eq hu hv).ge).symm
  apply (s.fits.maps_approximateAction_of_scaled L s.m (g.tame hu) (g.tame hv) arrow).congr
  exact h.mono fun i hi => congrArg Units.val hi.1

end Gauge

structure Hop (s : MeasurementStage j) (sh : Shape) where
  code : s.f.I → sh.Code
  dir : sh.Q
  nominal : Bool → s.f.I → sh.Q → ℂ
  actual : Bool → s.f.I → ℕ → sh.Q → ℂ

variable {s : MeasurementStage j} {sh : Shape} {C : ℕ}

/-- Gauge with `MarkedDisk` service for code cap exponent C. -/
def Gauge.Seaworthy (g : Gauge s sh) (C : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in s.f.V, DiskEstimates sh C g.D ε (height s i)

namespace Hop

open Shape OAI.Analysis

variable (h : Hop s sh)

structure Rated (C : ℕ) : Prop where
  cap : ∀ᶠ i in s.f.V, sh.CodeBounds (h.code i) (height s i ^ C)
  port (a) : ∀ᶠ i in s.f.V, sh.AdmissibleEndpoint (h.code i) (height s i) (h.nominal a i)
  drift (a) : ∀ᶠ i in s.f.V, Tendsto (h.actual a i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud (𝓝 (h.nominal a i))
  along (i a b) : EqOutside h.dir (h.nominal a i) (h.nominal b i)
  along' (i n a b) : EqOutside h.dir (h.actual a i n) (h.actual b i n)

abbrev frame (a : Bool) (i : s.f.I) : GL sh.Wire ℂ :=
  sh.flag (h.code i) (h.nominal a i)

abbrev picture (g : Gauge s sh) a := g.read (h.frame a)

abbrev tag (L : ℕ) (i : s.f.I) :=
  sh.Label (h.code i) h.dir (s.rootsOfUnityOrder L (s.f.n i))

variable {h} {g : Gauge s sh}

lemma Rated.fitted (r : h.Rated C) (hg : g.Seaworthy C) (a) :
    g.Fitted (h.frame a) := by
  filter_upwards [hg 1 one_pos, r.cap, r.port a] with i s hc hp using s.port hc hp

variable {L : ℕ} [Fact L.Prime] {ε : ℝ}

abbrev tests (h : Hop s sh) (g : Gauge s sh) (ε : ℝ) a b i (t : h.tag L i) :=
  HasHorizontalDisk ε (height s i) g.D (h.nominal a i) (h.nominal b i) t

private lemma enough_girth (g : Gauge s sh) (L : ℕ) [Fact L.Prime] :
    ∀ᶠ i in s.f.V, height s i ^ g.D ≤ (s.rootsOfUnityOrder L (s.f.n i) : ℝ) := by
  have e : (g.E : ℝ) < 2 * s.R := by
    have := g.room
    have := s.R_big
    exact_mod_cast show g.E < 2 * s.R by unfold Gauge.E; omega
  filter_upwards [s.f.tendsto.eventually ((s.rootsOfUnityOrder_growth L).hi.gt e)] with i hi
  rw [Real.rpow_natCast] at hi
  unfold height
  rw [← pow_mul]
  exact hi.le

lemma Rated.menu (r : h.Rated C) (hg : g.Seaworthy C) (hε : 0 < ε) a b :
    ∀ᶠ i in s.f.V, ∃ (m : Finset (h.tag L i)) (B : ℝ),
      (∀ t ∈ m, h.tests g ε a b i t) ∧
      ∀ᶠ n in OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud, HasLogDisks (height s i) B m (h.actual a i n) (h.actual b i n) := by
  filter_upwards [hg ε hε, enough_girth g L, r.cap, r.port a, r.port b,
    r.drift a, r.drift b] with i v he hc ha hb da db
  obtain ⟨m, hm⟩ := v.menu _ _ he hc ha hb (r.along i a b)
  obtain ⟨B, hB⟩ := hm.fetch
  refine ⟨m, B, hm.test, ?_⟩
  filter_upwards [(da.prodMk_nhds db).eventually hB] with n hn using hn (r.along' i n a b)

lemma Rated.disk [HasMatrixPermutationModels] (r : h.Rated C) (hg : g.Seaworthy C)
    {a b} (t : ∀ i, h.tag L i)
    (ht : ∀ᶠ i in s.f.V, h.tests g ε a b i (t i)) :
    ∃ c, Disc c ∧ c 0 = h.picture g b ∧
      ∀ z : s.f.I → Circle, (∀ᶠ i in s.f.V, z i ∈ (t i).good) →
        c (rim z) = LimitState.relabel (fun i => fly ((t i).jump (z i))) (h.picture g a) := by
  obtain ⟨f, hf⟩ := (ht.mono fun _ h => h.runs).choice
  let F (z : DiscPoints s.f.I) := fun i => f i (z i)
  have fit z : g.Fitted (F z) := hf.mono fun i hi => hi.trims _ (z i).2
  refine ⟨fun z => g.read (F z), s.m.disc (g.lit (hf.mono fun _ h => h.horiz)
    (hf.mono fun _ h => h.trims)), g.coincide (fit _) (r.fitted hg _) (hf.mono fun _ h =>
      h.start), ?_⟩
  intro z hz
  obtain ⟨u, hu⟩ := ((hf.and hz).mono fun i hi => hi.1.exit _ hi.2).choice
  obtain ⟨M, hM⟩ := (hu.mono fun i hi => hi.2.2).choice
  have fu : g.Fitted u := hu.mono fun _ hi => hi.1
  have e : g.read u = h.picture g a :=
    g.coincide fu (r.fitted hg _) (hu.mono fun _ hi => hi.2.1)
  rw [← e]
  exact g.turned fu (fit _) M _ hM

end Hop

end OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.Statement
section

/-!
# Flag transport and Fourier frame agreement

A flag program admits transports with horizontal estimates and with the specified local Fourier
frames on its torus paths.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open OAI.NumberTheory.Transcendence.Schanuel Filter ModelComparison TorusPaths Calibration
open scoped Topology

def FlagConstruction : Prop :=
  ∀ [StateSpace.Facts] [Recenter.Laws] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime]
    {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
    {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}
    (g : TwoStageEncoding B d),
  ∃ E, ∀ s : MeasurementStage (P.job d.d), E + 10*d.R ≤ s.N →
   ∀ F : Sprite g.preset s, (∀ arc, (g.profile E F arc).ScaledTame s.K.tall s.S s.N) ∧
    ∀ logs : Bool → s.f.I → ℕ → ThetaLimit n → ℂ,
      (∀ᶠ i in s.f.V, ∀ arc, Tendsto (logs arc i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
        (𝓝 ((F.torusCenters i).ℓ arc false false))) →
     ∀ (b : MeasurementData s) (U ε : ℝ), 1 ≤ U → 0 < ε →
      ∃ w y, MonodromyApproximation b g E F (w := w) y U ε ∧
        y.MatchesFrames ThetaLimit.v ThetaLimit.w (fun m e => e.selectExceptional (g.code m false) (g.code m true)) logs

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.PathComposition
section

/-!
# Composition of flag transports along paths

Compose the local transports with the two identifications at each change of code. The
intermediate endpoint gives the common-path estimate and the final endpoint gives the arc
estimate.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction

open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis Circuit MovingFlags OAI.NumberTheory.Transcendence.Schanuel.Growth
open Filter Matrix Polylogarithm MatrixModels TorusPaths ModelComparison
open scoped Alphabet Topology

variable [StateSpace.Facts]

section

variable {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}

abbrev panel (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) :=
  w.rack.prod (s.words sh.Wire)

abbrev LegDoor (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) (i : s.f.I) :=
  let X := (panel s sh w).post j.plan (s.f.n i)
  (GateSystem.Gate X X)

abbrev Track (s : MeasurementStage j) (sh : Shape) (w : WidthProfile) :=
  ∀ i, LegDoor s sh w i

abbrev Roll (s : MeasurementStage j) (sh : Shape) :=
  Register s.batch s.band sh.Wire

variable {s : MeasurementStage j} {sh : Shape} [Recenter.Laws]

structure Carries (b : MeasurementData s) (w : WidthProfile) (x y : Roll s sh)
    (t : Track s sh w) (cost : ℝ) : Prop where
  band : y.Band 0 1
  dist_le :
    ∀ a, b.Records (s.wordsBase _) x a →
    ∀ c, b.Records (s.wordsBase _) y c →
      ∀ᶠ i in s.f.V, dist (run (t i) (coach b w _ a i)) (coach b w _ c i) ≤ cost

namespace Carries

variable {b : MeasurementData s} {w : WidthProfile} {x y z : Roll s sh} {ε δ : ℝ}
  {t t' : Track s sh w}

lemma mono (h : Carries b w x y t ε) (le : ε ≤ δ) : Carries b w x y t δ :=
  ⟨h.band, fun _ a _ c => (h.dist_le _ a _ c).mono fun _ hi => hi.trans le⟩

lemma trans (h : Carries b w x y t ε) (k : Carries b w y z t' δ) :
    Carries b w x z (fun i => t' i * t i) (ε + δ) := by
  obtain ⟨m, hm⟩ := b.exists_records (s.wordsBase sh.Wire) h.band
  refine ⟨k.band, fun a ha c hc => ?_⟩
  filter_upwards [h.dist_le _ ha _ hm, k.dist_le _ hm _ hc] with i h k
  rw [mul_eq_seq, run_seq]
  exact (dist_triangle ..).trans (add_le_add (by rw [dist_run]; exact h) k)

lemma one (hx : x.Band 0 1) (pos : 0 < ε) : Carries b w x x (fun _ => 1) ε := by
  refine ⟨hx, fun a ha c hc => ?_⟩
  filter_upwards [(ha.close hc).eventually (ge_mem_nhds pos)] with i hi
  rw [one_eq_idG, run_id, coach, coach]
  exact (dist_pack_left ..).trans_le hi

end Carries

def Hop.Static (h : Hop s sh) (L : ℕ) [Fact L.Prime] (x : Roll s sh) : Prop :=
  ∀ u : ∀ i, GL sh.Wire (MatrixModels.R L (s.band i)),
    (∀ᶠ i in s.f.V, u i ∈ sh.returns (h.code i) h.dir _) →
    LimitState.relabel (fun i => fly (u i)) x = x

structure Ticket (b : MeasurementData s) (g : Gauge s sh) (h : Hop s sh)
    (L : ℕ) [Fact L.Prime] (w : WidthProfile) (U cost : ℝ) (t : Track s sh w) : Prop where
  travel : Carries b w (h.picture g false) (h.picture g true) t cost
  still : ∀ x, h.Static L x → ∀ r, b.RecordsWithin (s.wordsBase _) U x r →
    ∀ᶠ i in s.f.V, dist (run (t i) (coach b w _ r i)) (coach b w _ r i) ≤ cost

end

open Calibration

variable {p n L : ℕ} [Fact p.Prime]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Calibration.Base P} {d : PolylogEncodingShape P.h P.sel}

def Cap (G : TwoStageEncoding B d) (C : ℕ) : Prop :=
  ∀ᶠ m in D.U, ∀ full, d.shape.CodeBounds (G.code m full) (D.clock.k m ^ C)

/-- A journey on this stage. -/
structure Run (G : TwoStageEncoding B d) (s : MeasurementStage (P.job d.d)) where
  g : Gauge s d.shape
  C : ℕ
  cap : Cap G C
  sea : g.Seaworthy C
  F : Sprite G.preset s
  logs : Bool → s.f.I → ℕ → ThetaLimit n → ℂ
  drift : ∀ᶠ i in s.f.V, ∀ arc, Tendsto (logs arc i) OAI.NumberTheory.Transcendence.Schanuel.Calibration.cloud
    (𝓝 ((F.torusCenters i).ℓ arc false false))

namespace Run

variable {G : TwoStageEncoding B d} {s : MeasurementStage (P.job d.d)} (r : Run G s)
variable (arc : Bool) (e : PathStep (ThetaLimit n))

abbrev point (b : Bool) : Finset (ThetaLimit n) :=
  if b then e.dst .v .w else e.src .v

def hop : Hop s d.shape where
  code i := e.selectExceptional (G.code (s.f.n i) false) (G.code (s.f.n i) true)
  dir := e.dir .v .w
  nominal b i := mask (point e b) ((r.F.torusCenters i).ℓ arc false false)
  actual b i n := mask (point e b) (r.logs arc i n)

omit [StateSpace.Facts] in
private lemma side (x : ThetaLimit n → ℂ) (a b : Bool) :
    EqOutside (e.dir .v .w) (mask (point e a) x) (mask (point e b) x) := by
  intro q h
  cases a <;> cases b
  · rfl
  · exact e.mask_eq .v .w x h
  · exact (e.mask_eq .v .w x h).symm
  · rfl

private lemma nom_v (b i) :
    (r.hop arc .v).nominal b i = (r.F.torusCenters i).ℓ arc b false := by
  funext q
  change mask (point PathStep.v b) _ q = _
  cases b
  · simp [point, mask, PathStep.src]
  · simp only [point, ↓reduceIte, PathStep.dst, mask, Finset.mem_erase, Finset.mem_univ, and_true]
    cases q <;> first | rfl | simp [TorusCenters.ℓ, TorusCenters.q]

private lemma nom_w (b i) :
    (r.hop arc .w).nominal b i = (r.F.torusCenters i).ℓ arc true b := by
  funext q
  change mask (point PathStep.w b) _ q = _
  cases b <;> simp only [point, Bool.false_eq_true, ↓reduceIte, PathStep.src, PathStep.dst, mask,
    Finset.mem_erase, Finset.mem_univ, and_true]
  all_goals cases q <;> first | rfl | simp [TorusCenters.ℓ, TorusCenters.q]

private lemma weather (s : MeasurementStage (P.job d.d)) :
    ∀ᶠ i in s.f.V, s.clock.k i ^ 2 ≤ height s i / 100 ∧
      2 * Real.log 2 ≤ s.clock.k i ^ s.s := by
  filter_upwards [s.clock.grows.eventually (eventually_ge_atTop 100),
    s.S.grows.eventually (eventually_ge_atTop (2*Real.log 2))] with i hi hi'
  refine ⟨(le_div_iff₀ (by norm_num : (0:ℝ) < 100)).mpr ?_, hi'⟩
  unfold height
  refine le_trans ?_ (pow_le_pow_right₀ (s.clock.one_lt_k i).le (by decide : 3 ≤ 5))
  rw [pow_succ _ 2]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

private lemma port (full : Bool) (le : full ≤ arc) (v w : Bool) :
    ∀ᶠ i in s.f.V, d.shape.AdmissibleEndpoint (G.code (s.f.n i) full) (height s i)
      ((r.F.torusCenters i).ℓ arc v w) := by
  filter_upwards [weather s, r.F.exists_regularSplit] with i hi hb
  refine ⟨fun q => (hb.small arc v w q).trans hi.1, fun m hm => ?_⟩
  have fits : Calibration.Fits arc (s.clock.k i) s.clock.a m := by
    rcases eq_or_ne full arc with rfl | ne
    · exact G.fits hm
    have pair : full = false ∧ arc = true := by
      revert le ne
      cases full <;> cases arc <;> decide
    obtain ⟨rfl, rfl⟩ := pair
    exact Calibration.Fits.arc (G.fits hm) (s.clock.one_lt_k i).le
      (s.clock.a_lt.le.trans (by norm_num))
  have spin_eq : spin ∘ (r.F.torusCenters i).ℓ arc v w = (r.F.torusCenters i).q arc v w :=
    funext (hb.exp arc v w)
  rw [spin_dot, spin_eq]
  refine (hb.decay arc v w m fits).trans ?_
  have hm' : (1 : ℝ) ≤ m .u := by exact_mod_cast G.pos hm
  have half : 1 / (2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  rw [half, Real.exp_le_exp, neg_le_neg_iff]
  exact (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hm').trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀' (by norm_num)).mpr hi.2)
      (zero_le_one.trans hm'))

lemma rated (he : e.Allowed arc) : (r.hop arc e).Rated r.C := by
  refine ⟨?_, fun b => ?_, fun b => ?_,
    fun _ => side e _, fun _ _ => side e _⟩
  · filter_upwards [s.f.tendsto.eventually r.cap] with i hi
    have hk : s.clock.k i ≤ height s i :=
      le_self_pow₀ (s.clock.one_lt_k i).le (by decide)
    have hh : 0 ≤ height s i ^ r.C := pow_nonneg ((s.clock.k_pos i).le.trans hk) _
    have C := pow_le_pow_left₀ (s.clock.k_pos i).le hk r.C
    cases e
    · change d.shape.CodeBounds 0 _
      constructor
      · simpa using hh
      · simp
      · simp [hh]
    · exact (hi false).mono C
    · exact (hi true).mono C
  · cases e with
    | log q m =>
      filter_upwards [weather s, r.F.exists_regularSplit] with i hi hb
      change d.shape.AdmissibleEndpoint 0 _ (mask _ _)
      refine ⟨fun q => ?_, by simp⟩
      rw [mask]
      split
      · exact (hb.small ..).trans hi.1
      · rw [norm_zero]
        exact (sq_nonneg _).trans hi.1
    | v =>
      simp_rw [nom_v]
      exact r.port _ false (by simp) _ _
    | w =>
      simp_rw [nom_w]
      exact r.port _ true (he rfl).ge _ _
  · have cont : Continuous (mask (point e b) : (ThetaLimit n → ℂ) → ThetaLimit n → ℂ) := by
      refine continuous_pi fun q => ?_
      unfold mask
      split
      · exact continuous_apply _
      · exact continuous_const
    filter_upwards [r.drift] with i hi
    exact cont.continuousAt.tendsto.comp (hi arc)

omit [StateSpace.Facts] in
private lemma log_avail (q : ThetaLimit n) (m : Finset (ThetaLimit n)) :
    (PathStep.log q m).Allowed arc := by intro h; cases h
omit [StateSpace.Facts] in
private lemma v_avail : (PathStep.v : PathStep (ThetaLimit n)).Allowed arc := by intro h; cases h
omit [StateSpace.Facts] in
private lemma w_avail : (PathStep.w : PathStep (ThetaLimit n)).Allowed true := fun _ => rfl

abbrev pre (m : Finset (ThetaLimit n)) (i : s.f.I) :=
  d.shape.flag 0 (mask m ((r.F.torusCenters i).ℓ arc false false))

abbrev shade (m : Finset (ThetaLimit n)) :=
  r.g.read (r.pre arc m)

private lemma pre_fit (m) : r.g.Fitted (r.pre arc m) :=
  (r.rated arc (.log .v m) (log_avail _ _ _)).fitted r.sea false

abbrev zeroRoll :=
  KummerComparison.geometricTateProfile s r.g.wt d.shape.grade

private lemma origin : r.shade arc ∅ = r.zeroRoll := by
  have e : r.pre arc ∅ = 1 := by
    funext i
    change d.shape.flag 0 _ = 1
    rw [Shape.flag_zero]
    have em : mask ∅ ((r.F.torusCenters i).ℓ arc false false) = 0 := funext fun _ => by simp [mask]
    rw [em]
    simp
  unfold shade Gauge.read Gauge.profile Shape.series
  rw [e, map_one]

private lemma junction :
    ∀ᶠ i in s.f.V, TransitionBounds d (G.code (s.f.n i)) (s.clock.k i ^ (1 + D.a / 16))
      (r.F.torusCenters i) := by
  filter_upwards [s.f.tendsto.eventually G.junction, r.F.exists_regularSplit] with i hj hb using
    hj s.s s.s_mem _ _ _ hb

private lemma to_first : r.shade arc Finset.univ = (r.hop arc .v).picture r.g false := by
  refine r.g.same (b := 1 + D.a / 16) (by linarith only [D.a_pos]) (r.pre_fit arc _)
    ((r.rated arc _ (v_avail _)).fitted r.sea false) ?_
  filter_upwards [r.junction] with i hi
  have eq : mask Finset.univ ((r.F.torusCenters i).ℓ arc false false) = _ :=
    show _ = (r.F.torusCenters i).ℓ arc false false from funext fun q => by simp [mask]
  rw [pre, eq, Hop.frame, nom_v]
  exact hi.first arc

private lemma to_last :
    (r.hop true .v).picture r.g true = (r.hop true .w).picture r.g false := by
  refine r.g.same (b := 1 + D.a / 16) (by linarith only [D.a_pos])
    ((r.rated _ _ (v_avail _)).fitted r.sea true)
    ((r.rated _ _ w_avail).fitted r.sea false) ?_
  filter_upwards [r.junction] with i hi
  rw [Hop.frame, nom_v, Hop.frame, nom_w]
  exact hi.second

private lemma end_common :
    G.nominal r.F false = (r.hop false .v).frame true := by
  funext i
  rw [Hop.frame, nom_v]
  rfl

private lemma end_arc :
    G.nominal r.F true = (r.hop true .w).frame true := by
  funext i
  rw [Hop.frame, nom_w]
  rfl

lemma tame : (G.profile r.g.E r.F arc).ScaledTame s.K.tall s.S s.N := by
  change (r.g.profile (G.nominal r.F arc)).ScaledTame _ _ _
  apply r.g.tame
  cases arc
  · rw [r.end_common]
    exact (r.rated _ _ (v_avail _)).fitted r.sea _
  · rw [r.end_arc]
    exact (r.rated _ _ w_avail).fitted r.sea _

variable [Fact L.Prime] [Recenter.Laws]

structure Paid (b : MeasurementData s) (w : WidthProfile) (U δ : ℝ)
    (y : TransportFamily (view s L d.shape) w) : Prop where
  pos : 0 < δ
  ticket (arc : Bool) (e : PathStep (ThetaLimit n)) : e.Allowed arc →
    Ticket b r.g (r.hop arc e) L w U δ (fun i => y.leg arc i e)

variable {b : MeasurementData s} {w : WidthProfile} {U δ : ℝ} {y : TransportFamily (view s L d.shape) w} {r}

private lemma Paid.log (h : r.Paid b w U δ y) (l : List (ThetaLimit n)) :
    Carries b w r.zeroRoll (r.shade arc l.toFinset)
      (fun i => coordinateProduct (y.leg arc i) l) (((l.length : ℝ) + 1) * δ) := by
  induction l with
  | nil =>
    rw [← r.origin arc, List.toFinset_nil]
    exact Carries.one (r.g.band (r.pre_fit _ _)) (by simpa using h.pos)
  | cons q l ih =>
    rw [List.toFinset_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.trans (h.ticket arc _ (log_avail _ q l.toFinset)).travel

private lemma Paid.via (h : r.Paid b w U δ y) :
    Carries b w r.zeroRoll ((r.hop arc .v).picture r.g true)
      (y.prefixTransport arc) ((((Fintype.card (ThetaLimit n)) : ℝ) + 1) * δ + δ) := by
  have ih := h.log arc Finset.univ.toList
  rw [Finset.toList_toFinset, Finset.length_toList, Finset.card_univ, r.to_first] at ih
  exact ih.trans (h.ticket arc _ (v_avail _)).travel

private lemma Paid.total (h : r.Paid b w U δ y) :
    Carries b w r.zeroRoll (r.g.read (G.nominal r.F arc))
      (y.total arc) (((Fintype.card (ThetaLimit n) : ℝ) + 3) * δ) := by
  cases arc with
  | false =>
    rw [r.end_common]
    exact (h.via false).mono (by linarith only [h.pos])
  | true =>
    rw [r.end_arc]
    have ih := h.via true
    rw [r.to_last] at ih
    exact (ih.trans (h.ticket true _ w_avail).travel).mono (le_of_eq (by ring))

lemma Paid.landing {ε : ℝ} (h : r.Paid b w U δ y)
    (le : ((Fintype.card (ThetaLimit n) : ℝ) + 3) * δ ≤ ε)
    (thin : w.ScaleBounded (P.job d.d)) (sized : (P.job d.d).plan.Sized w.rack) :
    MonodromyApproximation b G r.g.E r.F y U ε := by
  refine ⟨thin, sized, fun arc => ((h.total arc).mono le).dist_le, fun x hx z hz => ?_⟩
  have e : δ ≤ ε := (le_mul_of_one_le_left h.pos.le (by
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card (ThetaLimit n))])).trans le
  exact ((h.ticket true _ w_avail).still x hx z hz).mono fun _ hi => hi.trans e

end Run

end OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction

end
end
