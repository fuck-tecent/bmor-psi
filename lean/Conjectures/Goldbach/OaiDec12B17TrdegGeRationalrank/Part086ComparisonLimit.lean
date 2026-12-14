import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part116Basic
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part072RegisterSynchronization

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.BoundedRealizations
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable (b : MeasurementData s)

section
variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

/-- Realizable by a hatched reel. -/
def Lit (U : ℝ) (x : LimitState s.batch (fun i => X (s.f.n i))) : Prop :=
  ∃ y, b.RecordsWithin X U x y ∧ b.H.admissiblePair _ (b.still _ y)

variable {U : ℝ} {x : LimitState s.batch (fun i => X (s.f.n i))}

lemma lit_anchor (hn : ∃ C, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ C)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ U) :
    Lit b X U (LimitState.anchor s.batch _ t) := by
  have hx := s.f.sized_block X hn
  have hg : b.H.admissiblePair (j.plan.block X) (.ghz _ _ _
      (fun n => j.plan.K n * 0) (fun n => j.plan.K n * t)) := by
    refine b.H.ghz_small hx (.of_forall fun n => (j.plan.warm_block _ n).1)
      _ _ ⟨t, .of_forall fun n => ?_⟩
    have ht' := mul_nonneg (j.plan.K_pos n).le ht
    rw [mul_zero, mul_comm t]
    exact ⟨neg_nonpos.mpr ht', ht', le_rfl⟩
  refine ⟨_, b.recordsWithin_of_disk X (Growth.StateFamily.caps_anchor _ _ ht hu) (Growth.StateFamily.represents_anchor ..),
    b.H.of_eventually (b.H.perm (j.plan.readLabel X) hg) (.of_forall fun i _ _ => ?_)⟩
  rw [MeasurementData.still, MeasurementData.disk, Growth.StateFamily.anchor, (b.T i).record_anchor _ ht]
  rfl

variable {b X}

lemma Lit.relabel (h : Lit b X U x)
    (e : ∀ n, X n ≃ Y n) (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    Lit b Y U (x.relabel (fun i => e (s.f.n i))) := by
  obtain ⟨_, h, hh⟩ := h
  let E : Perm (bandRack X) (bandRack Y) := fun n _ => Equiv.arrowCongr (.refl _) (e n)
  exact ⟨_, h.relabel Y he, b.H.perm E hh⟩

variable {Y}

lemma Lit.pack (h : Lit b X U x)
    {y} (k : Lit b Y U y) :
    Lit b (fun n => X n × Y n) U (x.pack y) := by
  obtain ⟨_, h, hh⟩ := h
  obtain ⟨_, k, hk⟩ := k
  exact ⟨_, h.pack k, b.H.perm (MeasurementData.zip X Y) (b.H.pack hh hk)⟩

end

open MatrixModels

variable {L : ℕ} [Fact L.Prime] [HasSubmoduleCharts] {I : Type} [Fintype I] [DecidableEq I]
variable {U : ℝ}

lemma Seat.lit (P : Seat s L I) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hu : t + r ≤ U) :
    Lit b (s.wordsBase I) U ((P.read t).shift r) := by
  have qc : s.batch.QuasiAdditiveEquiv (fun i => chart (P.pull i)) :=
    CompatibleRadixScale.qiso_chart ⟨s.weight_tendsto, _, s.width_tendsto⟩ _
  rw [read, reading_eq, ← LimitState.relabel_shift qc, LimitState.shift_pack, LimitState.shift_anchor,
    LimitState.shift_anchor, zero_add]

  obtain ⟨C,hC⟩ := s.bus_bdd I
  have h : ∀ᶠ i in s.f.V,
      s.batch.weight i * (width (cold (P.pull i)) + width (hot (P.pull i))) ≤ C := by
    filter_upwards [hC] with i hi
    rwa [← width_prod, width_congr (chart (P.pull i))]

  refine Lit.relabel _ (Lit.pack
    (lit_anchor b (fun n => cold (P n)) ⟨C,?_⟩ hr ((le_add_of_nonneg_left ht).trans hu))
    (lit_anchor b (fun n => hot (P n)) ⟨C,?_⟩ (add_nonneg ht hr) hu))
    (fun n => chart (P n)) qc
  · exact h.mono fun i hi => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (width_nonneg _)) (s.batch.nonneg i)).trans hi
  · exact h.mono fun i hi => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (width_nonneg _)) (s.batch.nonneg i)).trans hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.TripodComparisons
section

/-!
# Tripod comparisons

Combine finitely many elementary comparison configurations to obtain the approximations
used in the four-point inequality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

/-- Three marks. -/
inductive Mark
  | left | right | mid

/-- Frames: a subject, a seat at each mark, and a double
of subject & seat at each mark. -/
inductive Shot
  | star
  | seat (m : Mark)
  | alt (m : Mark)
  | chair (m : Mark)

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

variable (b : MeasurementData s) (P : OperatorAdmissibility s.f) (ε : ℝ)

structure Pose {R : Rack} (k : RegisterAccess X R)
    (z : Family s.f b.E R) (A : PairedOperator s.f R)
    (strict : Prop) (u v r : Frame s X) where
  /-- Stand-in actor / mixed command -/
  G : PairedOperator s.f R
  ok : P.arc.ok G
  same : strict → P.same.ok G
  sync : RegistersAgree b k ε v (play G z)
  /-- Seat -/
  a : Family s.f b.E R
  seat : RegistersAgree b k 0 u a
  admissiblePair : b.H.admissiblePair _ a
  /-- Double of seat -/
  c : Family s.f b.E R
  chair : RegistersAgree b k 0 r c
  warm : b.H.admissiblePair _ c
  /-- Bridge -/
  D : PairedOperator s.f R
  okD : P.arc.ok D
  loc : A.EventuallyEqLocal (D * G)
  turn : Close ε (play D c) a

structure Photo (x : Shot → Frame s X) where
  R : Rack
  k : RegisterAccess X R
  z : Family s.f b.E R
  admissiblePair : b.H.admissiblePair _ z
  A : PairedOperator s.f R
  ok : P.arc.ok A
  sync : RegistersAgree b k ε (x .star) (play A z)
  pose (m : Mark) : Pose X b P ε k z A (m = .mid)
    (x (.seat m)) (x (.alt m)) (x (.chair m))

def Sharp (x : Shot → Frame s X) :=
  ∀ ε : ℝ, 0 < ε → Nonempty (Photo X b P ε x)

namespace Sharp

lemma cold (slim : Slim s X) :
    Sharp X b P (fun _ => LimitState.anchor s.batch _ 0) := by
  intro ε he
  let M := bandRack X
  let z := project b M M (fun i => StateLimit.cold (b.engine i) _)
  have size : j.plan.Sized M :=
    j.plan.sized_bandRack_of_block X (s.f.sized_block X slim)
  have admissiblePair : b.H.admissiblePair _ z := b.H.pack (b.H.cold size) (b.H.cold size)
  have seat : RegistersAgree b (basic X M) 0 (LimitState.anchor s.batch _ 0) z :=
    sync_basic (b.records_cold X) (.zero _)
  have star : RegistersAgree b (basic X M) ε (LimitState.anchor s.batch _ 0) (play 1 z) := by
    rw [play_one]
    exact sync_basic (b.records_cold X) ((Close.zero _).weaken he.le)
  refine ⟨⟨_, basic X M, z, admissiblePair, 1, P.arc.one, star, fun _ =>
    ⟨1, P.arc.one, fun _ => P.same.one, star, z, seat, admissiblePair, z, seat, admissiblePair,
      1, P.arc.one, ?_, ?_⟩⟩⟩
  · rw [one_mul]
    exact .of_forall fun _ => .of_forall fun _ => rfl
  · rw [play_one]
    exact (Close.zero _).weaken he.le

variable {b P X}
variable {x : Shot → Frame s X}

lemma relabel (h : Sharp X b P x) (e : ∀ n, X n ≃ Y n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    Sharp Y b P (fun t => (x t).relabel (fun i => e (s.f.n i))) := by
  intro ε hε
  obtain ⟨p⟩ := h ε hε
  exact ⟨{ p with
    k := p.k.relabel Y e
    sync := p.sync.relabel Y e he
    pose := fun m => { p.pose m with
      sync := (p.pose m).sync.relabel Y e he
      seat := (p.pose m).seat.relabel Y e he
      chair := (p.pose m).chair.relabel Y e he } }⟩

variable {Y}

lemma pack {y} (h : Sharp X b P x) (g : Sharp Y b P y) :
    Sharp (fun n => X n × Y n) b P (fun t => (x t).pack (y t)) := by
  intro ε hε
  obtain ⟨p⟩ := h _ (half_pos hε)
  obtain ⟨q⟩ := g _ (half_pos hε)
  rw [← add_halves ε]
  refine ⟨{
    R := p.R.prod q.R
    k := p.k.pack q.k
    z := p.z.pack q.z
    admissiblePair := b.H.pack p.admissiblePair q.admissiblePair
    A := p.A.par q.A
    ok := P.arc.par p.ok q.ok
    sync := by rw [play_par]; exact p.sync.pack q.sync
    pose := fun m => ?_
  }⟩
  let i := p.pose m
  let j := q.pose m
  refine {
    G := i.G.par j.G
    ok := P.arc.par i.ok j.ok
    same := fun h => P.same.par (i.same h) (j.same h)
    sync := by rw [play_par]; exact i.sync.pack j.sync
    a := i.a.pack j.a
    seat := by simpa only [zero_add] using i.seat.pack j.seat
    admissiblePair := b.H.pack i.admissiblePair j.admissiblePair
    c := i.c.pack j.c
    chair := by simpa only [zero_add] using i.chair.pack j.chair
    warm := b.H.pack i.warm j.warm
    D := i.D.par j.D
    okD := P.arc.par i.okD j.okD
    loc := ?_
    turn := by rw [play_par]; exact i.turn.pack j.turn
  }
  rw [PairedOperator.par_mul_par]
  filter_upwards [i.loc, j.loc] with _ hi hj
  filter_upwards [hi, hj] with _ hi hj
  rw [PairedOperator.loc_par, PairedOperator.loc_par, hi, hj]

lemma pi {J : Type} [fj : Fintype J] [de : DecidableEq J]
    {f : J → Shot → Frame s X} (h : ∀ k, Sharp X b P (f k)) :
    Sharp (fun n => J → X n) b P (fun t => LimitState.packPi (fun k => f k t)) := by
  revert de f
  induction J, fj using nary_induction with
  | empty J =>
    intro de f h
    have slim : Slim s (fun n => J → X n) := by
      refine ⟨0, .of_forall fun i => ?_⟩
      rw [width_fiber_pi, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    convert cold _ b P slim using 1
    funext t
    rw [← LimitState.packPi_anchor, LimitState.packPi_inj]
    exact fun k => isEmptyElim k
  | @peel J _ di i ih =>
    intro de f h
    obtain rfl : di = de := Subsingleton.elim ..
    rw [funext (fun t => LimitState.packPi_splitAt (fun k => f k t) i)]
    exact ((h i).pack (ih (f := fun k => f k) fun k => h k)).relabel _
      (fun n => (peelAdd i (fun _ => X n)).symm.toEquiv) (.addEquiv _)

end Sharp

omit [Recenter.Laws] in
lemma Slim.pi {X : ℕ → Type} [∀ n, Alphabet (X n)]
    (h : Slim s X) (J : Type) [Fintype J] : Slim s (fun n => J → X n) := by
  obtain ⟨W,h⟩ := h
  refine ⟨∑ _ : J, W, h.mono fun i hi => ?_⟩
  rw [width_fiber_pi, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.DistanceBounds
section

/-!
# Distance estimates for compared measurements

Transfer a four-point configuration to the finite-place model. Compare its squared
distances and obtain the sharp inequality for the arc and common measurements.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable {X : ℕ → Type}
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]

variable {b : MeasurementData s} {P : OperatorAdmissibility s.f} {θ : s.f.I → Phases}
variable {ε δ : ℝ}

section
variable {R : Rack} (F : AdmissibleDistanceComparison P b.H () θ R)
variable {g h : PairedOperator s.f R} {x y : Family s.f b.E R}

omit [Recenter.Laws] in
private lemma bound_close
    (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hc : Close ε (play g x) (play h y)) :
    dist (F.pt g x) (F.pt h y) ≤ ε :=
  le_of_forall_pos_le_add fun a ha => by
    obtain ⟨i,hc,hi⟩ := (hc.and (F.contract hg hh hx hy a ha)).exists
    exact hi.trans (add_le_add (hc () (θ i)) le_rfl)

variable (slim : Slim s X) {k : RegisterAccess X R} {u v : Frame s X}
include slim

private lemma upper
    (hg : P.arc.ok g) (hh : P.arc.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k ε u (play g x)) (hv : RegistersAgree b k δ v (play h y)) :
    dist (F.pt g x) (F.pt h y) ≤ rad (u.sq v) + (ε + δ) := by
  obtain ⟨d,hd,l⟩ := hu.sound slim hv
  refine le_of_forall_pos_le_add fun a ha =>
    ge_of_tendsto ((hd.add_const _).add_const _) ?_
  filter_upwards [l, F.contract hg hh hx hy a ha] with i li hi
  refine hi.trans (add_le_add ?_ le_rfl)
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (li (θ i)))

private lemma lower
    (hg : P.same.ok g) (hh : P.same.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k ε u (play g x)) (hv : RegistersAgree b k δ v (play h y)) :
    rad (u.sq v) ≤ dist (F.pt g x) (F.pt h y) + (ε + δ) := by
  obtain ⟨d,hd,l⟩ := hu.sound slim hv
  refine le_of_tendsto_of_tendsto hd ((F.detect hg hh hx hy).add_const _) ?_
  filter_upwards [l] with i li
  specialize li (θ i)
  rw [dist_comm, Real.dist_eq] at li
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans li)

private lemma exact_sq
    (hg : P.same.ok g) (hh : P.same.ok h)
    (hx : b.H.admissiblePair _ x) (hy : b.H.admissiblePair _ y)
    (hu : RegistersAgree b k 0 u (play g x)) (hv : RegistersAgree b k 0 v (play h y)) :
    u.sq v = algebraMap ℝ _ (dist (F.pt g x) (F.pt h y) ^ 2) := by
  have a := upper F slim (P.incl hg) (P.incl hh) hx hy hu hv
  have b := lower F slim hg hh hx hy hu hv
  simp only [add_zero] at a b
  rw [le_antisymm a b]
  exact hu.clear slim hv

end

/-- Stand-in squared distance. -/
abbrev bill (x : Shot → Frame s X) (m : Mark) :=
  (x (.alt m)).sq (x (.chair m))

variable {x : Shot → Frame s X}

namespace Photo

variable (t : Photo X b P ε x) (F : AdmissibleDistanceComparison P b.H () θ t.R)
variable (slim : Slim s X)

private abbrev star := F.pt t.A t.z
private abbrev sit (m : Mark) := F.pt 1 (t.pose m).a

variable (m : Mark)

private lemma seat :
    RegistersAgree b t.k 0 (x (.seat m)) (play 1 (t.pose m).a) := by
  rw [play_one]; exact (t.pose m).seat

private lemma chair :
    RegistersAgree b t.k 0 (x (.chair m)) (play 1 (t.pose m).c) := by
  rw [play_one]; exact (t.pose m).chair

private lemma switch :
    dist (dist (t.star F) (t.sit F m))
      (dist (F.pt (t.pose m).G t.z) (F.pt 1 (t.pose m).c)) ≤ ε := by
  let r := t.pose m
  have sub : dist (t.star F) (F.pt r.D r.c) = dist (F.pt r.G t.z) (F.pt 1 r.c) := by
    rw [star, F.sameLoc t.ok (P.arc.mul r.okD r.ok) t.admissiblePair r.loc,
      ← F.dist_mul r.okD r.ok P.arc.one t.admissiblePair r.warm, mul_one]
  rw [← sub]
  refine (dist_dist_dist_le ..).trans ?_
  rw [dist_self, zero_add, dist_comm]
  refine bound_close F r.okD P.arc.one r.warm r.admissiblePair ?_
  rw [play_one]
  exact r.turn

include slim

private lemma charge :
    dist (t.star F) (t.sit F m) ≤ rad (bill x m) + 2 * ε := by
  let r := t.pose m
  have a := sub_le_iff_le_add'.mp ((le_abs_self _).trans (t.switch F m))
  have b := upper F slim r.ok P.arc.one t.admissiblePair r.warm r.sync (t.chair m)
  refine (a.trans (add_le_add b le_rfl)).trans_eq ?_
  rw [bill, add_zero, add_assoc, two_mul]

private lemma payment :
    rad (bill x .mid) ≤ dist (t.star F) (t.sit F .mid) + 2 * ε := by
  let r := t.pose .mid
  have a := t.switch F .mid
  rw [dist_comm, Real.dist_eq] at a
  replace a := sub_le_iff_le_add'.mp ((le_abs_self _).trans a)
  have b := lower F slim (r.same rfl) P.same.one t.admissiblePair r.warm r.sync (t.chair .mid)
  refine (b.trans (add_le_add a le_rfl)).trans_eq ?_
  rw [add_zero, add_assoc, two_mul]

include t in
private lemma clear : Clear (bill x m) :=
  (t.pose m).sync.clear slim (t.pose m).chair

variable (spin_ok : Spinnable P) (e : ∀ n, X n ≃ X n)
variable (iso : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i)))
variable (fixed : (x .star).relabel (fun i => e (s.f.n i)) = x .star)
include spin_ok iso fixed F

private lemma spin_star :
    dist (t.star F) (F.pt (spin t.k e * t.A) t.z) ≤ ε + ε := by
  have ok : P.arc.ok (spin t.k e) := P.incl (spin_ok _)
  have sy := t.sync.spin_play e iso
  rw [fixed, ← play_mul] at sy
  have a := upper F slim t.ok (P.arc.mul ok t.ok) t.admissiblePair t.admissiblePair t.sync sy
  rwa [LimitState.sq_self, rad_zero, zero_add] at a

private lemma spin_bound :
    dist (t.star F) (F.pt (spin t.k e) (t.pose m).a) ≤ rad (bill x m) + 4 * ε := by
  have a := t.spin_star F slim spin_ok e iso fixed
  have ok : P.arc.ok (spin t.k e) := P.incl (spin_ok _)
  have h := F.dist_mul ok t.ok P.arc.one t.admissiblePair (t.pose m).admissiblePair
  rw [mul_one] at h
  refine ((dist_triangle ..).trans (add_le_add a
    (h.trans_le (t.charge F slim m)))).trans_eq ?_
  ring

private lemma tripod :
    Nonempty (Tripod.{1} ε
      ((x (.seat .left)).relabel (fun i => e (s.f.n i)))
      (x (.seat .right)) (x (.seat .mid))
      (bill x .left) (bill x .right) (bill x .mid)) := by
  have ok : P.same.ok (spin t.k e) := spin_ok _
  have sx := (t.pose .left).seat.spin_play e iso
  exact ⟨{
    Y := F.Y
    p := F.pt (spin t.k e) (t.pose .left).a
    q := t.sit F .right
    m := t.sit F .mid
    x := t.star F
    pq := exact_sq F slim ok P.same.one
      (t.pose .left).admissiblePair (t.pose .right).admissiblePair sx (t.seat .right)
    mp := exact_sq F slim P.same.one ok
      (t.pose .mid).admissiblePair (t.pose .left).admissiblePair (t.seat .mid) sx
    mq := exact_sq F slim P.same.one P.same.one
      (t.pose .mid).admissiblePair (t.pose .right).admissiblePair (t.seat .mid) (t.seat .right)
    p_clear := t.clear slim .left
    q_clear := t.clear slim .right
    m_clear := t.clear slim .mid
    xp := t.spin_bound F slim .left spin_ok e iso fixed
    xq := t.charge F slim .right
    xm := t.payment F slim
  }⟩

end Photo

lemma Sharp.cn (h : Sharp X b P x)
    (slim : Slim s X) (spin_ok : Spinnable P) (germConj : DistanceComparison P b.H () θ)
    (e : ∀ n, X n ≃ X n)
    (iso : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i)))
    (fixed : (x .star).relabel (fun i => e (s.f.n i)) = x .star)
    (mid : x (.seat .mid) = ((x (.seat .left)).relabel
      (fun i => e (s.f.n i))).geo (x (.seat .right)) CAT.halfTime) :
    bill x .mid ≤ bill x .left / 2 + bill x .right / 2 -
      ((x (.seat .left)).relabel (fun i => e (s.f.n i))).sq (x (.seat .right)) / 4 := by
  refine Tripod.limit.{0,1} ?_ mid
  intro ε he
  obtain ⟨t⟩ := h ε he
  obtain ⟨F⟩ := germConj.foil t.R (b.H.sized t.admissiblePair)
  exact t.tripod F slim spin_ok e iso fixed

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ComparisonLimit
section

/-!
# Passing to an exact comparison

Combine approximate comparisons and pass to the limit. Arbitrarily accurate data imply
the exact four-point inequality.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}
variable {L : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {b : MeasurementData s} {P : OperatorAdmissibility s.f}
variable {rel : Peer s L I} {x y : Scene s I} {U ε : ℝ}

namespace ApproximateComparison

variable (v : ApproximateComparison b P rel x y U ε)

private abbrev key := basic (s.wordsBase I) v.M

private lemma sync : RegistersAgree b v.key ε x (play v.A v.z) := by
  obtain ⟨_,h,c⟩ := v.arc
  exact sync_basic h c

variable [Fact L.Prime] [MatrixModels.HasSubmoduleCharts]
variable (T : Probe s L I) (cap : T.temp + T.shift ≤ U)
include cap

private lemma paired (strict : Prop) (h : T.matched rel) :
    Nonempty (Pose _ b P ε v.key v.z v.A strict T.arcScene y T.baseScene) := by
  obtain ⟨_,hy,cy⟩ := v.common
  obtain ⟨u,hu,wu⟩ := T.arc.lit b T.temp_nonneg T.shift_nonneg cap
  obtain ⟨r,hr,wr⟩ := T.base.lit b T.temp_nonneg T.shift_nonneg cap
  exact ⟨{
    G := v.C
    ok := P.incl v.okC
    same := fun _ => v.okC
    sync := sync_basic hy cy
    a := project b v.M _ u
    seat := sync_basic hu (.zero _)
    admissiblePair := b.H.pack (b.H.cold v.sized) wu
    c := project b v.M _ r
    chair := sync_basic hr (.zero _)
    warm := b.H.pack (b.H.cold v.sized) wr
    D := v.D
    okD := v.okD
    loc := v.loc
    turn := v.turn T h _ hu _ hr
  }⟩

private lemma single (strict : Prop) (ns : ¬ strict) (he : 0 < ε) :
    Nonempty (Pose _ b P ε v.key v.z v.A strict T.arcScene x T.arcScene) := by
  obtain ⟨u,hu,wu⟩ := T.arc.lit b T.temp_nonneg T.shift_nonneg cap
  exact ⟨{
    G := v.A
    ok := v.okA
    same := fun h => (ns h).elim
    sync := v.sync
    a := project b v.M _ u
    seat := sync_basic hu (.zero _)
    admissiblePair := b.H.pack (b.H.cold v.sized) wu
    c := project b v.M _ u
    chair := sync_basic hu (.zero _)
    warm := b.H.pack (b.H.cold v.sized) wu
    D := 1
    okD := P.arc.one
    loc := by
      rw [one_mul]
      exact .of_forall fun _ => .of_forall fun _ => rfl
    turn := by rw [play_one]; exact (Close.zero _).weaken he.le
  }⟩

end ApproximateComparison

private def castList (x y : Scene s I) (S T U : Probe s L I) (mix : Bool) :
    Shot → Scene s I
  | .star => x
  | .seat .left => S.arcScene
  | .seat .right => T.arcScene
  | .seat .mid => U.arcScene
  | .alt .left => if mix then x else y
  | .alt .right => y
  | .alt .mid => y
  | .chair .left => if mix then S.arcScene else S.baseScene
  | .chair .right => T.baseScene
  | .chair .mid => U.baseScene

variable [Fact L.Prime] [MatrixModels.HasSubmoduleCharts]
variable (pre : ∀ U : ℝ, 1 ≤ U → ∀ ε : ℝ, 0 < ε → Nonempty (ApproximateComparison b P rel x y U ε))
include pre

private lemma sharp {S T U : Probe s L I} {mix : Bool}
    (hs : mix = false → S.matched rel) (ht : T.matched rel) (hu : U.matched rel) :
    Sharp (s.wordsBase I) b P (castList x y S T U mix) := by
  intro ε he
  obtain ⟨v⟩ := pre (max 1 (max (S.temp + S.shift) (max (T.temp + T.shift)
    (U.temp + U.shift)))) (le_max_left ..) ε he
  refine ⟨{
    R := _
    k := v.key
    z := v.z
    admissiblePair := v.admissiblePair
    A := v.A
    ok := v.okA
    sync := v.sync
    pose := fun m => Classical.choice ?_
  }⟩
  cases m with
  | left =>
    cases mix with
    | false => exact v.paired S (by simp) _ (hs rfl)
    | true => exact v.single S (by simp) _ (by simp) he
  | right => exact v.paired T (by simp) _ ht
  | mid => exact v.paired U (by simp) _ hu

private lemma balance {θ : s.f.I → Phases}
    (spin_ok : Spinnable P) (germConj : DistanceComparison P b.H () θ) : Balance rel x y := by
  intro r g iso fixed S T U mix hs ht hu mid
  have slot := fun i => sharp pre (hs i) (ht i) (hu i)
  have slim : Slim s (s.wordsBase I) := s.bus_bdd I
  have cn := (Sharp.pi slot).cn (slim.pi _) spin_ok germConj g iso fixed mid
  simpa only [bill, LimitState.sq_packPi, castList, apply_ite₂ LimitState.sq] using cn

end

theorem ApproximationImpliesBalance.of_submoduleCharts [MatrixModels.HasSubmoduleCharts] : ApproximationImpliesBalance := by
  intro _ _ p _ j s b L _ I _ _ P θ spin_ok germConj rel x y pre
  exact balance pre spin_ok germConj

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison

end
end
