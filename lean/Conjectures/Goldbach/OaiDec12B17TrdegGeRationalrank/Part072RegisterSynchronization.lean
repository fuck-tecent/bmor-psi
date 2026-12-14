import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part015ReflectionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part028CalibratedStageProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part043ReturnTests
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part058SubmoduleValuation

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.TripodLimit
section

/-!
# The four-point bound from approximate tripods

Realize a chord exactly and approximate the other distances. Taking arbitrarily accurate
approximations yields the sharp bound for squared distances in the real germ field.
-/

noncomputable section

open OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Growth

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel CAT OAI.Analysis Filter Topology
open scoped Alphabet

variable {ι : Type*} {u : Ultrafilter ι}

/-- Radius corresponding to a finite square. -/
def rad (x : RealGerm u) : ℝ := √x.toReal

def Clear (x : RealGerm u) := x = algebraMap ℝ _ (rad x ^ 2)

lemma rad_nonneg (x : RealGerm u) : 0 ≤ rad x := Real.sqrt_nonneg _

lemma rad_eq {x : RealGerm u} {d : ℝ} (h : x = algebraMap ℝ _ (d^2)) (hd : 0 ≤ d) :
    rad x = d := by
  rw [rad, h, RealGerm.toReal_ofReal, Real.sqrt_sq hd]

lemma clear {x : RealGerm u} {d : ℝ} (h : x = algebraMap ℝ _ (d^2)) (hd : 0 ≤ d) :
    Clear x := by
  rw [Clear, rad_eq h hd]
  exact h

@[simp] lemma rad_zero : rad (0 : RealGerm u) = 0 := rad_eq (by simp) le_rfl

variable [StateSpace.Facts] {B : ScaledFamily ι} {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

universe v

/-- Approximate tripod realization at motor accuracy `ε`.
`P,Q,M` represent the left, right, middle markers,
`dP,dQ,dM` are target squared distances to the motor.
-/
structure Tripod (ε : ℝ) (P Q M : LimitState B X) (dP dQ dM : RealGerm B.U) where
  Y : Type v
  [metric : MetricSpace Y]
  [cat : Space Y]
  p : Y
  q : Y
  m : Y
  x : Y
  pq : P.sq Q = algebraMap ℝ _ (dist p q ^ 2)
  mp : M.sq P = algebraMap ℝ _ (dist m p ^ 2)
  mq : M.sq Q = algebraMap ℝ _ (dist m q ^ 2)
  p_clear : Clear dP
  q_clear : Clear dQ
  m_clear : Clear dM
  xp : dist x p ≤ rad dP + 4 * ε
  xq : dist x q ≤ rad dQ + 2 * ε
  xm : rad dM ≤ dist x m + 2 * ε

instance fieldbpd39p0 : OAI.projectionType (@Tripod.metric) := @Tripod.metric
instance fieldbpd39p1 : OAI.projectionType (@Tripod.cat) := @Tripod.cat

namespace Tripod

variable {P Q M : LimitState B X} {dP dQ dM : RealGerm B.U} {ε : ℝ}

private lemma mid (t : Tripod ε P Q M dP dQ dM) (h : M = P.geo Q halfTime) :
    t.m = chord t.p t.q halfTime := by
  subst M
  apply eq_chord
  · refine le_of_sq_le_sq (algebraMap_le_algebraMap (β := RealGerm B.U) |>.mp ?_)
      (mul_nonneg halfTime.2.1 dist_nonneg)
    rw [← t.mp, LimitState.sq_geo_left, mul_pow, map_mul, ← t.pq, map_pow]
  · refine le_of_sq_le_sq (algebraMap_le_algebraMap (β := RealGerm B.U) |>.mp ?_)
      (mul_nonneg (sub_nonneg.mpr halfTime.2.2) dist_nonneg)
    rw [← t.mq, LimitState.sq_geo_right, mul_pow, map_mul, ← t.pq, map_pow, map_sub, map_one]

private lemma inequality (t : Tripod ε P Q M dP dQ dM) (h : M = P.geo Q halfTime) :
    max 0 (rad dM - 2 * ε) ^ 2 ≤
      (rad dP + 4 * ε) ^ 2 / 2 + (rad dQ + 2 * ε) ^ 2 / 2 -
      rad (P.sq Q) ^ 2 / 4 := by
  have hm := pow_le_pow_left₀ (le_max_left _ _)
    (max_le dist_nonneg (sub_le_iff_le_add.mpr t.xm)) 2
  rw [t.mid h] at hm
  refine (hm.trans (cn ..)).trans ?_
  rw [coe_halfTime, rad_eq t.pq dist_nonneg]
  linear_combination (pow_le_pow_left₀ dist_nonneg t.xp 2) / 2 +
    (pow_le_pow_left₀ dist_nonneg t.xq 2) / 2

lemma limit (T : ∀ ε : ℝ, 0 < ε → Nonempty (Tripod ε P Q M dP dQ dM))
    (h : M = P.geo Q halfTime) :
    dM ≤ dP / 2 + dQ / 2 - P.sq Q / 4 := by
  have L : Continuous (fun ε => max 0 (rad dM - 2 * ε) ^ 2) := by fun_prop
  have R : Continuous (fun ε => (rad dP + 4 * ε) ^ 2 / 2 + (rad dQ + 2 * ε) ^ 2 / 2 -
      rad (P.sq Q) ^ 2 / 4) := by fun_prop
  have h0 := le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ))
    L.continuousWithinAt R.continuousWithinAt
    (mem_of_superset self_mem_nhdsWithin fun ε he => (T ε he).some.inequality h)
  obtain ⟨t⟩ := T 1 one_pos
  simp only [mul_zero, sub_zero, add_zero, max_eq_right (rad_nonneg _)] at h0
  replace h0 := (algebraMap_le_algebraMap (β := RealGerm B.U)).mpr h0
  rwa [map_sub, map_add, map_div₀, map_div₀, map_div₀, map_ofNat, map_ofNat,
    ← t.m_clear, ← t.p_clear, ← t.q_clear, ← clear t.pq dist_nonneg] at h0

end Tripod
end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.FourPointInequality
section

/-!
# The mixed four-point inequality

A midpoint in the arc measurement yields an inequality whose distances can use both the
arc and common measurements. This is the hypothesis for the later mixed length bounds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis MatrixModels OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] {p : ℕ} [Fact p.Prime] {job : CalibrationProblem p}
variable (s : MeasurementStage job) (L : ℕ) (I : Type) [Fintype I]

abbrev Scene := Register s.batch s.band I

/-- Wire subgroups, static. -/
abbrev Seat := ∀ n, Port L (s.bits n) I

/-- Relation pairing arc seats with common seats.
Argument order arc first. -/
abbrev Peer := Seat s L I → Seat s L I → Prop

/-- One seat request. `arc` is always meaningful;
`base` is its common coordinate when used. -/
structure Probe where
  arc : Seat s L I
  base : Seat s L I
  temp : ℝ
  shift : ℝ
  temp_nonneg : 0 ≤ temp
  shift_nonneg : 0 ≤ shift

/-- Packed slot bus permutation (static). -/
abbrev Pivot (r : ℕ) := ∀ n, Equiv.Perm (Fin r → ComplexDigits (s.bits n) I)

variable {s L I} {r : ℕ}

abbrev Seat.pull (S : Seat s L I) : ∀ i, Port L (s.band i) I := fun i => S (s.f.n i)

/-- The real measurement of a submodule in a scene. -/
abbrev Seat.score (S : Seat s L I) (x : Scene s I) := valAt x S.pull

abbrev Seat.read (S : Seat s L I) (t : ℝ) : Scene s I :=
  reading s.batch S.pull t

abbrev Pivot.pull (g : Pivot s I r) :
    ∀ i, Equiv.Perm (Fin r → ComplexDigits (s.band i) I) :=
  fun i => g (s.f.n i)

namespace Probe

abbrev arcScene (P : Probe s L I) : Scene s I :=
  (P.arc.read P.temp).shift P.shift

abbrev baseScene (P : Probe s L I) : Scene s I :=
  (P.base.read P.temp).shift P.shift

abbrev matched (P : Probe s L I) (rel : Peer s L I) :=
  rel P.arc P.base

end Probe

abbrev stack (P : Fin r → Probe s L I) :=
  LimitState.packPi (fun j => (P j).arcScene)

/-- Balancing inequality. `x` arc state, `y` common state.
`mixed j = true` for using the arc presentation in that slot.
-/
def Balance (rel : Peer s L I) (x y : Scene s I) : Prop :=
  ∀ r (g : Pivot s I r),
    s.batch.QuasiAdditiveEquiv g.pull →
    LimitState.relabel g.pull (LimitState.packPi (fun _ => x)) = LimitState.packPi (fun _ => x) →
    ∀ (P Q M : Fin r → Probe s L I) (mixed : Fin r → Bool),
      (∀ j, mixed j = false → (P j).matched rel) →
      (∀ j, (Q j).matched rel) →
      (∀ j, (M j).matched rel) →
      stack M = LimitState.geo (LimitState.relabel g.pull (stack P)) (stack Q) CAT.halfTime →
      ∑ j, y.sq (M j).baseScene ≤
        (∑ j, if mixed j then x.sq (P j).arcScene else y.sq (P j).baseScene) / 2 +
        (∑ j, y.sq (Q j).baseScene) / 2 -
        (LimitState.relabel g.pull (stack P)).sq (stack Q) / 4

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons
section

/-!
# Approximate comparisons of two measurements

Give comparison data in which the arc and common states are approximated from the same
input. A third map compares the two data sets at the archimedean and finite places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section
variable {p : Plan} {f : SelectedScales p} {X : Rack} {E : StateFamily f}

/-- Static permutation as a command. -/
abbrev whirr (f : SelectedScales p) (r : Perm X X) : PairedOperator f X :=
  PairedOperator.perm f X (fun i => r (f.n i))

def Spinnable (P : OperatorAdmissibility f) : Prop :=
  ∀ {X} (r : Perm X X), P.same.ok (whirr f r)

/-- Archimedean run of a command. -/
abbrev play (g : PairedOperator f X) (z : Family f E X) : Family f E X :=
  Family.run (fun i _ _ => g.arch i) z

end

section
variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}

/-- With left spectator register. -/
abbrev project (b : MeasurementData s) (M X : Rack) (z : b.Strip X) : Family s.f b.E (M.prod X) :=
  Family.pack (.cold _ _ _) (b.still _ z)

variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]

structure ApproximateComparison (b : MeasurementData s) (P : OperatorAdmissibility s.f) (rel : Peer s L I)
    (x y : Scene s I) (U ε : ℝ) where
  M : Rack
  sized : j.plan.Sized M

  z : Family s.f b.E (M.prod (s.words I))
  admissiblePair : b.H.admissiblePair _ z

  A : PairedOperator s.f (M.prod (s.words I))
  okA : P.arc.ok A
  arc : ∃ u, b.Records (s.wordsBase I) x u ∧ Close ε (play A z) (project b M _ u)

  C : PairedOperator s.f (M.prod (s.words I))
  okC : P.same.ok C
  common : ∃ u, b.Records (s.wordsBase I) y u ∧ Close ε (play C z) (project b M _ u)

  D : PairedOperator s.f (M.prod (s.words I))
  okD : P.arc.ok D
  loc : A.EventuallyEqLocal (D * C)
  turn (T : Probe s L I) : T.matched rel →
    ∀ u, b.RecordsWithin (s.wordsBase I) U T.arcScene u →
    ∀ v, b.RecordsWithin (s.wordsBase I) U T.baseScene v →
      Close ε (play D (project b M _ v)) (project b M _ u)

end

/-- Arbitrarily good previews with reflective foil imply balance. -/
def ApproximationImpliesBalance : Prop :=
  ∀ [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
    {s : MeasurementStage j} (b : MeasurementData s)
    {L : ℕ} [Fact L.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (P : OperatorAdmissibility s.f) (θ : s.f.I → Phases),
    Spinnable P → DistanceComparison P b.H () θ →
    ∀ (rel : Peer s L I) (x y : Scene s I),
      (∀ U : ℝ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → Nonempty (ApproximateComparison b P rel x y U ε)) →
      Balance rel x y

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.RegisterSynchronization
section

/-!
# Synchronization of product registers

Compare a family of product registers with a limit state after changing coordinates or
adjoining factors with zero measurement.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {W X Y Z : Rack}

lemma play_one (y : Family f E X) : play 1 y = y := Family.run_id y

lemma play_mul (g h : PairedOperator f X) (y : Family f E X) :
    play (g * h) y = play g (play h y) :=
  funext fun _ => funext fun _ => funext fun _ => run_seq ..

lemma play_par (g : PairedOperator f X) (h : PairedOperator f Y) (x : Family f E X) (y : Family f E Y) :
    play (g.par h) (x.pack y) = (play g x).pack (play h y) :=
  funext fun _ => funext fun _ => funext fun _ => run_par ..

lemma play_whirr (e : Perm X X) (x : Family f E X) :
    play (whirr f e) x = x.perm e := rfl

lemma perm_close {ε : ℝ} {x y : Family f E X} (h : Close ε x y) (e : Perm X Y) :
    Close ε (x.perm e) (y.perm e) :=
  h.run (e.act f)

/-- Swap middle factors. -/
def interlace (W X Y Z : Rack) :
    Perm ((W.prod X).prod (Y.prod Z)) ((W.prod Y).prod (X.prod Z)) :=
  (Perm.assoc _ _ _).trans (((Perm.refl _).prod
    ((Perm.assoc _ _ _).symm.trans (((Perm.swap _ _).prod (.refl _)).trans (.assoc _ _ _)))).trans
    (Perm.assoc _ _ _).symm)

private lemma interlace_pack
    (w : Family f E W) (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    ((w.pack x).pack (y.pack z)).perm (interlace W X Y Z) = (w.pack y).pack (x.pack z) := by
  simp only [interlace, Family.perm_trans, Family.perm_prod, Family.perm_refl,
    Family.perm_assoc, Family.perm_assoc_symm, Family.perm_swap]

end

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}

variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

abbrev Frame (s : MeasurementStage j) (X : ℕ → Type) [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)] :=
  LimitState s.batch (fun i => X (s.f.n i))

/-- Reordering to access a frame in a payload rack. -/
structure RegisterAccess (R : Rack) where
  M : Rack
  key : Perm R (M.prod (bandRack X))

variable {R T : Rack}

/-- Band relabeling. -/
abbrev mapPerm (M : Rack) (e : ∀ n, X n ≃ Y n) :
    Perm (M.prod (bandRack X)) (M.prod (bandRack Y)) :=
  (Perm.refl _).prod (fun n _ => Equiv.arrowCongr (.refl _) (e n))

/-- Pack band registers with spectator axes. -/
def bridge (M N : Rack) :
    Perm ((M.prod (bandRack X)).prod (N.prod (bandRack Y)))
      ((M.prod N).prod (bandRack (fun n => X n × Y n))) :=
  (interlace _ _ _ _).trans ((Perm.refl _).prod (MeasurementData.zip X Y))

def basic (M : Rack) : RegisterAccess X (M.prod (bandRack X)) := ⟨M, .refl _⟩

variable {X} (k : RegisterAccess X R)

abbrev RegisterAccess.relabel (e : ∀ n, X n ≃ Y n) (k : RegisterAccess X R) : RegisterAccess Y R :=
  ⟨k.M, k.key.trans (mapPerm X Y k.M e)⟩

variable {Y}

def RegisterAccess.pack (l : RegisterAccess Y T) : RegisterAccess (fun n => X n × Y n) (R.prod T) :=
  ⟨k.M.prod l.M, (k.key.prod l.key).trans (bridge X Y k.M l.M)⟩

/-- Transport relabeling to a spin of payload rack. -/
def spin (e : ∀ n, X n ≃ X n) : PairedOperator s.f R :=
  whirr s.f ((k.relabel X e).key.trans k.key.symm)

variable {k}

def RegistersAgree (b : MeasurementData s) (k : RegisterAccess X R) (ε : ℝ) (x : Frame s X)
    (z : Family s.f b.E R) : Prop :=
  ∃ U y, b.RecordsWithin X U x y ∧ Close ε (z.perm k.key) (project b k.M _ y)

variable {b : MeasurementData s} {ε δ : ℝ} {x : Frame s X} {z : Family s.f b.E R}

lemma sync_basic {M U y} (h : b.RecordsWithin X U x y)
    {z : Family s.f b.E (M.prod (bandRack X))} (hz : Close ε z (project b M _ y)) :
    RegistersAgree b (basic X M) ε x z :=
  ⟨_, _, h, by simpa only [basic, Family.perm_refl]⟩

namespace RegistersAgree

variable (Y) in
lemma relabel (h : RegistersAgree b k ε x z) (e : ∀ n, X n ≃ Y n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    RegistersAgree b (k.relabel Y e) ε (x.relabel (fun i => e (s.f.n i))) z := by
  obtain ⟨_,_,h,hz⟩ := h
  refine ⟨_, _, h.relabel Y he, ?_⟩
  have H := perm_close hz (mapPerm X Y k.M e)
  rw [← Family.perm_trans, project, mapPerm, Family.perm_prod, Family.perm_refl] at H
  exact H

lemma spin_play (h : RegistersAgree b k ε x z) (e : ∀ n, X n ≃ X n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    RegistersAgree b k ε (x.relabel (fun i => e (s.f.n i))) (play (spin k e) z) := by
  obtain ⟨_,_,h,hz⟩ := h.relabel X e he
  refine ⟨_, _, h, ?_⟩
  have : k.key.symm.trans k.key = Perm.refl _ := funext fun _ => funext fun _ =>
    Equiv.symm_trans_self _
  rw [spin, play_whirr, Family.perm_trans, ← Family.perm_trans _ k.key.symm,
    this, Family.perm_refl]
  exact hz

lemma pack (h : RegistersAgree b k ε x z) {l : RegisterAccess Y T} {y w} (g : RegistersAgree b l δ y w) :
    RegistersAgree b (k.pack l) (ε + δ) (x.pack y) (z.pack w) := by
  obtain ⟨U,_,h,hz⟩ := h
  obtain ⟨V,_,g,gw⟩ := g
  refine ⟨_, _, (h.mono (le_max_left U V)).pack (g.mono (le_max_right U V)), ?_⟩
  have H := perm_close (hz.pack gw) (bridge X Y k.M l.M)
  rw [← Family.perm_prod, ← Family.perm_trans, project, project, bridge,
    Family.perm_trans _ (interlace _ _ _ _), interlace_pack, Family.perm_prod,
    Family.perm_refl, Family.pack_cold] at H
  exact H

end RegistersAgree

def Slim (s : MeasurementStage j) (X : ℕ → Type) :=
  ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W

namespace RegistersAgree

open Topology

variable {y : Frame s X} {w : Family s.f b.E R}

lemma clear (slim : Slim s X) (h : RegistersAgree b k ε x z) (g : RegistersAgree b k δ y w) :
    Clear (x.sq y) := by
  obtain ⟨U,_,h,_⟩ := h
  obtain ⟨V,_,g,_⟩ := g
  obtain ⟨C,bd⟩ := b.exists_dist_le_of_recordsWithin X slim (max U V)
  obtain ⟨a,c,h,_⟩ := h.mono (le_max_left U V)
  obtain ⟨a',c',g,_⟩ := g.mono (le_max_right U V)
  let d i := dist (b.disk X i (a i)) (b.disk X i (a' i))
  have hmem : ∀ᶠ i in s.f.V, d i ∈ Set.Icc 0 (C+C) := by
    filter_upwards [bd (b.recordsWithin_of_disk X c h), bd (b.recordsWithin_of_disk X c' g)] with i ha ha'
    exact ⟨dist_nonneg, (dist_triangle_right ..).trans (add_le_add ha ha')⟩
  obtain ⟨t,ht,L⟩ := (isCompact_Icc (a := 0) (b := C+C)).ultrafilter_le_nhds (s.f.V.map d)
    (le_principal_iff.mpr hmem)
  change Tendsto d s.f.V (𝓝 t) at L
  refine ModelComparison.clear ((h.sq_eq g).symm.trans (s.batch.eval_tendsto_iff.mpr ?_)) ht.1
  exact (L.pow 2).congr' ((c.and c').mono fun _ hi => b.disk_dist_sq X hi.1 hi.2)

lemma sound (slim : Slim s X) (h : RegistersAgree b k ε x z) (g : RegistersAgree b k δ y w) :
    ∃ d, Tendsto d s.f.V (𝓝 (rad (x.sq y))) ∧
      ∀ᶠ i in s.f.V, ∀ θ, dist (dist (z i () θ) (w i () θ)) (d i) ≤ ε + δ := by
  have hc := h.clear slim g
  obtain ⟨_,u,h,hz⟩ := h
  obtain ⟨_,v,g,gw⟩ := g
  have L := h.tendsto g hc
  rw [Real.sqrt_sq (rad_nonneg _)] at L
  refine ⟨_, L, ?_⟩
  filter_upwards [hz, gw] with i hi gi θ
  have H := (dist_dist_dist_le ..).trans (add_le_add (hi () θ) (gi () θ))
  simpa only [Family.perm, Family.run, dist_run, project, Family.pack, dist_pack_left] using H

end RegistersAgree
end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end
