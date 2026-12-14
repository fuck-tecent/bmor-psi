import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Moments
section

/-!
# Reading off moments from calls

A pointwise ultralimit of hinge averages with bounded second moments
is integrable on the positive half-line. The integral is bounded by
half the positive-part second moment limit. Equality holds given
bounded fourth moments (uniform integrability).

Method: the limit of the second-order hinge spline is differentiable,
directly by the polynomial tangent inequalities.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Filter Set MeasureTheory
open scoped BigOperators Topology

variable {ι : Type*} {J : ι → Type*} [∀ i, Fintype (J i)]

/-- Pointwise hinge law, with a loose boundedness condition that does not
exclude escape of second moment. -/
structure HingeLaw (u : Ultrafilter ι) (s : ∀ i, J i → ℝ) (f : ℝ → ℝ) : Prop where
  lim (r : ℝ) : Tendsto (fun i => 𝔼 j, max (s i j - r) 0) u (𝓝 (f r))
  bdd : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C

namespace HingeLaw

variable {u : Ultrafilter ι} {s : ∀ i, J i → ℝ} {f : ℝ → ℝ}

def upper (u : Ultrafilter ι) (s : ∀ i, J i → ℝ) (r : ℝ) :=
  limUnder u (fun i => 𝔼 j, (max (s i j - r) 0)^2)

lemma nonneg (h : HingeLaw u s f) (r : ℝ) : 0 ≤ f r :=
  ge_of_tendsto' (h.lim r) fun _ => Finset.expect_nonneg fun _ _ => le_max_right ..

lemma anti (h : HingeLaw u s f) : Antitone f := fun a b e =>
  le_of_tendsto_of_tendsto' (h.lim b) (h.lim a) fun _ =>
    Finset.expect_le_expect fun _ _ => by gcongr

variable [∀ i, Nonempty (J i)]

lemma tendsto_upper (h : HingeLaw u s f) (r : ℝ) :
    Tendsto (fun i => 𝔼 j, (max (s i j - r) 0)^2) u (𝓝 (upper u s r)) := by
  obtain ⟨C,b⟩ := h.bdd
  let p i := 𝔼 j, (max (s i j - r) 0)^2
  have m : ∀ᶠ i in u, p i ∈ Icc 0 (2*(C + r^2)) := by
    filter_upwards [b] with i hi
    refine ⟨Finset.expect_nonneg (fun _ _ => sq_nonneg _), ?_⟩
    calc
      _ ≤ 𝔼 j, 2 * ((s i j)^2 + r^2) := by
        apply Finset.expect_le_expect
        intro j _
        rcases max_choice (s i j-r) 0 with e|e <;> rw [e] <;> nlinarith [sq_nonneg (s i j+r)]
      _ ≤ _ := by simpa [← Finset.mul_expect, Finset.expect_add_distrib]
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map p) m
  change Tendsto p u (𝓝 c) at hc
  rwa [upper, hc.limUnder_eq]

lemma upper_nonneg (h : HingeLaw u s f) (r : ℝ) : 0 ≤ upper u s r :=
  ge_of_tendsto' (h.tendsto_upper r) fun _ => Finset.expect_nonneg fun _ _ => sq_nonneg _

private lemma tangent (x t r : ℝ) :
    |max (x-t) 0 ^ 2 - max (x-r) 0 ^ 2 - (t-r)*(-2 * max (x-r) 0)| ≤ (t-r)^2 := by
  rcases le_total (x-t) 0 with h|h <;> rcases le_total (x-r) 0 with g|g <;>
    simp only [max_eq_left, max_eq_right, h, g] <;> rw [abs_le] <;>
    constructor <;> nlinarith [sq_nonneg (t-r), sq_nonneg (x-r), sq_nonneg (x-t)]

lemma hasDerivAt_upper (h : HingeLaw u s f) (r : ℝ) :
    HasDerivAt (upper u s) (-2 * f r) r := by
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun c hc => ?_)
  filter_upwards [Metric.ball_mem_nhds r hc] with t ht
  rw [smul_eq_mul, Real.norm_eq_abs]
  refine le_trans (b := (t-r)^2) ?_ ?_
  · apply le_of_tendsto' (((h.tendsto_upper t).sub (h.tendsto_upper r)).sub
        (((h.lim r).const_mul _).const_mul _)).abs
    intro i
    rw [Finset.mul_expect, Finset.mul_expect, ← Finset.expect_sub_distrib,
      ← Finset.expect_sub_distrib]
    exact (Finset.abs_expect_le ..).trans ((Finset.expect_le_expect fun _ _ =>
      tangent ..).trans (by simp))
  · rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (Metric.mem_ball.mp ht).le (abs_nonneg _)

lemma diff (h : HingeLaw u s f) (r t : ℝ) :
    2 * ∫ x in r..t, f x = upper u s r - upper u s t := by
  have l := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := r) (b := t)
    (fun x _ => h.hasDerivAt_upper x) (h.anti.intervalIntegrable.const_mul _)
  rw [intervalIntegral.integral_const_mul] at l
  linarith

lemma integrable (h : HingeLaw u s f) (r : ℝ) : IntegrableOn f (Ioi r) := by
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (upper u s r / 2) r
    (fun _ => h.anti.intervalIntegrable.1) tendsto_id ?_
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (h.nonneg ..)]
  exact Eventually.of_forall fun t => by linarith [h.diff r t, h.upper_nonneg t]

lemma integral_le (h : HingeLaw u s f) (r : ℝ) :
    2 * ∫ x in Ioi r, f x ≤ upper u s r :=
  le_of_tendsto' ((intervalIntegral_tendsto_integral_Ioi r (h.integrable r)
    tendsto_id).const_mul 2) fun t => by
      rw [h.diff]; exact sub_le_self _ (h.upper_nonneg t)

lemma integral_eq (h : HingeLaw u s f)
    (h4 : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^4 ≤ C) (r : ℝ) :
    2 * ∫ x in Ioi r, f x = upper u s r := by
  obtain ⟨C,b⟩ := h4
  have l : Tendsto (upper u s) atTop (𝓝 0) := by
    have d : Tendsto (fun x : ℝ => C / x^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
    refine squeeze_zero' (.of_forall h.upper_nonneg) ?_ d
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [le_div_iff₀ (by positivity)]
    apply le_of_tendsto ((h.tendsto_upper t).mul_const _)
    filter_upwards [b] with i hi
    rw [Finset.expect_mul]
    refine (Finset.expect_le_expect fun j _ => ?_).trans hi
    rcases le_total (s i j) t with e|e
    · rw [max_eq_right (sub_nonpos.mpr e), sq, zero_mul, zero_mul]
      positivity
    · rw [show 4 = 2 + 2 from rfl, pow_add]
      gcongr
      exact max_le (by linarith) (by linarith)
  have m := (intervalIntegral_tendsto_integral_Ioi r (h.integrable r)
    tendsto_id).const_mul 2
  simp only [id_eq, h.diff] at m
  simpa using tendsto_nhds_unique m (l.const_sub _)

variable {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] {x y : X}

lemma tendsto_second {g} (h : HingeLaw u s f) (k : HingeLaw u (-s) g) :
    Tendsto (fun i => 𝔼 j, (s i j)^2) u (𝓝 (upper u s 0 + upper u (-s) 0)) := by
  apply ((h.tendsto_upper 0).add (k.tendsto_upper 0)).congr
  intro i
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro j _
  simp only [sub_zero, Pi.neg_apply]
  rcases le_total 0 (s i j) with e|e
  · simp [max_eq_left e, max_eq_right (neg_nonpos.mpr e)]
  · simp [max_eq_right e, max_eq_left (neg_nonneg.mpr e)]

lemma dist_sq_le (h : HingeLaw u s (call x y)) (k : HingeLaw u (-s) (call y x))
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x y ^ 2 ≤ C := by
  rw [dist_sq_tail, tail_sq, tail_sq]
  exact (add_le_add (h.integral_le 0) (k.integral_le 0)).trans
    (le_of_forall_pos_le_add fun ε he => le_of_tendsto (h.tendsto_second k) (b ε he))

lemma tendsto_dist_sq (h : HingeLaw u s (call x y)) (k : HingeLaw u (-s) (call y x))
    (h4 : ∃ C : ℝ, ∀ᶠ i in u, 𝔼 j, (s i j)^4 ≤ C) :
    Tendsto (fun i => 𝔼 j, (s i j)^2) u (𝓝 (dist x y ^ 2)) := by
  rw [dist_sq_tail, tail_sq, tail_sq, h.integral_eq h4,
    k.integral_eq (by simpa [Even.neg_pow (show Even 4 by decide)])]
  exact h.tendsto_second k

end HingeLaw
end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Span
section

/-!
# Tropical span and origin inequalities

Two elementary laws of the action of matrix isomorphisms; we will prove them on the thermal
model and its stabilization, and derive stronger formulae abstractly.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}
    (X : ThermalReg w → Type*) [Wiring X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]

def SpanLaw : Prop :=
  ∀ {A B : ThermalReg w} (d g h k : (GateSystem.Gate A B)) (r s t : ℝ),
    (∀ᶠ i in w.U, ∃ α β γ : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      ‖γ‖ ≤ Real.exp (t / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i + γ • k.mat i) →
    ∀ x : X A, run d x ≤ shift (run g x) r ⊔ shift (run h x) s ⊔ shift (run k x) t

def OriginLaw (o : ∀ a, X a) : Prop :=
  ∀ {A B : ThermalReg w} (d : (GateSystem.Gate A B)) (r : ℝ),
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / w.temp i)) →
    run d (o A) ≤ shift (o B) r

variable {X}

lemma SpanLaw.two (hX : SpanLaw X) (d g h : (GateSystem.Gate A B)) (r s : ℝ)
    (H : ∀ᶠ i in w.U, ∃ α β : ℂ,
      ‖α‖ ≤ Real.exp (r / w.temp i) ∧
      ‖β‖ ≤ Real.exp (s / w.temp i) ∧
      d.mat i = α • g.mat i + β • h.mat i)
    (x : X A) : run d x ≤ shift (run g x) r ⊔ shift (run h x) s := by
  refine (hX d g h h r s s ?_ x).trans (sup_le le_rfl le_sup_right)
  filter_upwards [H] with i h
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨a, b, 0, ha, hb, by rw [norm_zero]; positivity, by simpa⟩

lemma SpanLaw.congr_le (hX : SpanLaw X) (d g : (GateSystem.Gate A B))
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x ≤ run g x := by
  refine (hX.two d g g 0 0 ?_ x).trans (by simp)
  exact H.mono fun i hi => ⟨1, 0, by simp, by simp, by simpa⟩

lemma SpanLaw.congr (hX : SpanLaw X) (d g : (GateSystem.Gate A B))
    (H : ∀ᶠ i in w.U, d.mat i = g.mat i) (x : X A) :
    run d x = run g x :=
  (hX.congr_le d g H x).antisymm (hX.congr_le _ _ (H.mono fun _ hi => hi.symm) x)

lemma OriginLaw.bound {o : ∀ a, X a} (hX : OriginLaw X o) (d : (GateSystem.Gate A B)) (r : ℝ)
    (H : ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp (r / w.temp i)) :
    run d (o A) ≤ shift (o B) r := by
  refine hX d r fun ε he => H.mono fun i hi => hi.trans (Real.exp_le_exp.mpr ?_)
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (w.temp_pos i).le

lemma OriginLaw.tight {o : ∀ a, X a} (hX : OriginLaw X o) (d : (GateSystem.Gate A B))
    (H : Tight w.U w.temp d.mat) :
    run d (o A) ≤ o B := by
  simpa using (hX d 0 fun ε he => by simpa using H ε he)

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.SingularValues
section

/-!
# Unitary gates and scaled singular value criterion
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit Spectrum
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

lemma Tight.unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) :
    Tight w.U w.temp M :=
  .of_norm_le (fun i => (w.temp_pos i).le) (.of_forall fun i =>
    (CStarRing.norm_of_mem_unitary (U := M i) ⟨mul_eq_one_comm.mp (h i), h i⟩).le)

def unitary (A : ThermalReg w) (M : Mats A.toFrame A)
    (h : ∀ i, M i * (M i)ᴴ = 1) : (GateSystem.Gate A A) :=
  ⟨M, fun i => (M i)ᴴ, .tight h (fun i => mul_eq_one_comm.mp (h i))
    (.unitary _ _ h) (.unitary _ _ fun i => by simpa using mul_eq_one_comm.mp (h i))⟩

@[simp] lemma mat_unitary (A : ThermalReg w) (M : Mats A.toFrame A) (h) :
    (unitary A M h).mat = M := rfl

lemma phase_rot (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (i : ι) :
    diagonal (f i) * (diagonal (f i))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext j
  change _ * starRingEnd ℂ (f i j) = 1
  rw [Complex.mul_conj', h, Complex.ofReal_one, one_pow]

abbrev phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) : (GateSystem.Gate A A) :=
  unitary A _ (phase_rot A f h)

@[simp] lemma mat_phase (A : ThermalReg w) (f : ∀ i, A i → ℂ) (h) (i : ι) :
    (phase A f h).mat i = diagonal (f i) := rfl

/-- If normalized pitch L²-bounds are known, use log-det to check the
first (centering) condition of admissibility. -/
lemma Admissible.of_det (A : ThermalReg w) (M : Mats A.toFrame A)
    (s : ∀ i, LogSVD (M i))
    (h : Tendsto (fun i => w.temp i * Real.log ‖(M i).det‖ / Fintype.card (A i)) w.U (𝓝 0))
    (b : ∃ C : ℝ, ∀ᶠ i in w.U, 𝔼 j, (w.temp i * (s i).pitch j)^2 ≤ C) :
    Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j) :=
  ⟨h.congr (fun i => by rw [Finset.expect_eq_sum_div_card, (s i).log_det, ← Finset.mul_sum,
    Finset.card_univ]), b⟩

/-- Replace a matrix isomorphism with one using a different expression for the same matrix. -/
def remat (d : (GateSystem.Gate A B)) (M : Mats B.toFrame A) (h : d.mat = M) : (GateSystem.Gate A B) :=
  ⟨M, d.back, h ▸ d.ok⟩

section

variable (A) (M : Mats A.toFrame A) (s : ∀ i, LogSVD (M i))

def leftStave : (GateSystem.Gate A A) := unitary A _ (fun i => (s i).left_mul)
def rightStave : (GateSystem.Gate A A) := unitary A _ (fun i => (s i).right_mul)

variable (h : Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j))

include h in
lemma mat_splitStave :
    ((GateSystem.seq (rightStave A M s) (GateSystem.seq (dial A h) (leftStave A M s)))).mat = M := by
  funext i
  rw [mat_seq, mat_seq, mat_dial, expDiag]
  simp only [mul_div_cancel_left₀ _ (w.temp_pos i).ne']
  exact (s i).eq_mul.symm

def ofStave : (GateSystem.Gate A A) := remat _ _ (mat_splitStave A M s h)

@[simp] lemma mat_ofStave : (ofStave A M s h).mat = M := rfl

lemma splitStave (d : (GateSystem.Gate A A)) (e : d.mat = M) :
    d = (GateSystem.seq (rightStave A M s) (GateSystem.seq (dial A h) (leftStave A M s))) :=
  ext (e.trans (mat_splitStave A M s h).symm)

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Retraction
section

/-!
# More tests passing through stabilization; retraction to a complete source

Besides equality on two gates, inequalities between one gate
and a join of three gates (including shifts) survive stabilization
provided they were valid with all spectators.

We also develop a useful canonical approximation device: the CAT projection
to the pure locus (for complete source). This is a simple way of getting
continuous families of approximations, with strip, volume, and other
constraints obeyed *exactly*.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable

open ShiftedLattice CAT
universe u v

variable {R : Type u} [GateSystem R] [Coherent R]
variable (X : R → Type v) [Wires X]
variable [∀ A, MetricSpace (X A)] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
variable [∀ A, Space (X A)] [∀ A, Priced (X A)] [LatticeAction X] [Stabilize.{u,v}]

variable {X} {A B : R}

theorem shift_run_le_sup3
    (d e f g : (GateSystem.Gate A B)) (s t u v : ℝ)
    (h : ∀ (C : R) (x : X ((GateSystem.pair A C))),
      shift (run ((GateSystem.par d idG)) x) s ≤
        shift (run ((GateSystem.par e idG)) x) t ⊔ shift (run ((GateSystem.par f idG)) x) u ⊔ shift (run ((GateSystem.par g idG)) x) v)
    (y : Stable X A) :
    shift (run d y) s ≤ shift (run e y) t ⊔ shift (run f y) u ⊔ shift (run g y) v := by
  apply gap_le_zero.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  obtain ⟨C,c,x,hx⟩ := dense y (show 0 < ε / 4 by positivity)
  have hall (k : (GateSystem.Gate A B)) (r : ℝ) :
      dist ((Wiring.pack (shift (run k y) r) (pure c)))
        (pure (shift (run ((GateSystem.par k idG)) x) r)) ≤ ε / 4 := by
    have hk : (Wiring.pack (run k y) (pure c)) = run ((GateSystem.par k idG)) ((Wiring.pack y (pure c))) := by simp
    rw [LatticeAction.shift_pack, pure_shift, hk, pure_run, dist_shift, dist_run]
    exact hx.le
  have hgap := gap_eq_zero.mpr (pure_le.mpr (h C x))
  rw [← LatticeAction.gap_pack_right _ _ (pure c), LatticeAction.sup_pack, LatticeAction.sup_pack]
  suffices ∀ a b z w : Stable X ((GateSystem.pair B C)), gap z w = 0 →
      dist a z + dist b w ≤ ε → gap a b ≤ ε by
    refine this _ _ _ _ hgap ?_
    rw [pure_sup, pure_sup]
    calc
      _ ≤ ε / 4 + (ε / 4 + ε / 4 + ε / 4) := add_le_add (hall ..) ((ShiftedLattice.dist_sup_le ..).trans

          (add_le_add ((ShiftedLattice.dist_sup_le ..).trans (add_le_add (hall ..) (hall ..))) (hall ..)))
      _ = _ := by ring
  intro a b z w hgw hd
  have he := (dist_gap_le a b z w).trans hd
  rwa [hgw, Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg ..)] at he

theorem dense_totallyBounded {s : Set (Stable X A)}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s, ∃ x : X ((GateSystem.pair A B)), dist ((Wiring.pack y (pure b))) (pure x) < ε := by
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp hs _ (half_pos hε)
  obtain ⟨B, b, hb⟩ := dense_finset ht.toFinset (half_pos hε)
  refine ⟨B, b, fun y hy => ?_⟩
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hc hy)
  obtain ⟨x,hx⟩ := hb z (ht.mem_toFinset.mpr hz)
  refine ⟨x, (dist_triangle _ ((Wiring.pack z (pure b))) _).trans_lt ?_⟩
  rw [dist_pack_right]
  exact (add_lt_add (Metric.mem_ball.mp hyz) hx).trans_eq (add_halves _)

variable [∀ A, CompleteSpace (X A)] [∀ A, Nonempty (X A)]

private theorem retract_ex (y : Stable X A) :
    ∃ x : X A, Projects (Set.range pure) y (pure x) := by
  have hp := (Geoconvex.range_iso isometry_pure).projects
    ((completeSpace_iff_isComplete_range isometry_pure.isUniformInducing).mp inferInstance)
    (Set.range_nonempty _) y
  obtain ⟨x,hx⟩ := hp.mem
  exact ⟨x, hx.symm ▸ hp⟩

def retract (y : Stable X A) : X A :=
  (retract_ex y).choose

theorem projects_retract (y : Stable X A) :
    Projects (Set.range pure) y (pure (retract y)) :=
  (retract_ex y).choose_spec

theorem eq_retract {y : Stable X A} {x : X A}
    (h : dist y (pure x) ≤ dist y (pure (retract y))) : x = retract y :=
  pure_inj.mp ((projects_retract y).unique (Set.mem_range_self _) h)

theorem dist_pure_retract_le (y : Stable X A) (x : X A) :
    dist y (pure (retract y)) ≤ dist y (pure x) :=
  (projects_retract y).dist_le (Set.mem_range_self _)

@[simp] theorem retract_pure (x : X A) : retract (pure x) = x := by
  symm
  apply eq_retract
  rw [dist_self]
  exact dist_nonneg

theorem dist_retract_le (y z : Stable X A) :
    dist (retract y) (retract z) ≤ dist y z := by
  rw [← dist_pure]
  exact (projects_retract y).contract (projects_retract z)

theorem continuous_retract :
    Continuous (retract : Stable X A → X A) :=
  (show LipschitzWith 1 _ from LipschitzWith.of_dist_le_mul fun y z => by
    rw [NNReal.coe_one, one_mul]; exact dist_retract_le ..).continuous

theorem dense_retract {s : Set (Stable X A)}
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : R) (b : X B), ∀ y ∈ s,
      dist ((Wiring.pack y (pure b))) (pure (retract ((Wiring.pack y (pure b))))) < ε := by
  obtain ⟨B,b,h⟩ := dense_totallyBounded hs hε
  refine ⟨B,b,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := h y hy
  exact (dist_pure_retract_le _ x).trans_lt hx

theorem retract_run (g : (GateSystem.Gate A B)) (y : Stable X A) :
    retract (run g y) = run g (retract y) := by
  symm
  apply eq_retract
  rw [pure_run, dist_run]
  calc
    _ ≤ _ := dist_pure_retract_le y (run (invG g) (retract (run g y)))
    _ = _ := by rw [pure_run, ← dist_run g y, run_inv']

theorem retract_shift (y : Stable X A) (s : ℝ) :
    retract (shift y s) = shift (retract y) s := by
  symm
  apply eq_retract
  rw [pure_shift, dist_shift]
  calc
    _ ≤ _ := dist_pure_retract_le y (shift (retract (shift y s)) (-s))
    _ = _ := by rw [pure_shift, ← dist_shift y _ s, neg_shift_cancel]

theorem monotone_retract : Monotone (retract : Stable X A → X A) := by
  intro y z h
  rw [← sup_eq_right]
  apply eq_retract
  apply le_of_sq_le_sq _ dist_nonneg
  have he := dist_sup_inf_le y z (pure (retract y)) (pure (retract z))
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h, ← pure_sup, ← pure_inf] at he
  have hm := pow_le_pow_left₀ dist_nonneg
    (dist_pure_retract_le y (retract y ⊓ retract z)) 2
  exact le_of_add_le_add_right ((add_le_add_right hm _).trans (he.trans_eq (add_comm ..)))

@[simp] theorem vol_retract (y : Stable X A) : vol (retract y) = vol y := by
  have h := pow_le_pow_left₀ dist_nonneg
    (dist_pure_retract_le y (shift (retract y) (vol y - vol (retract y)))) 2
  rw [pure_shift, dist_comm y (shift ..), dist_shift_sq, vol_pure, dist_comm y] at h
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by linear_combination h) (sq_nonneg _)))

theorem gap_retract_le (y z : Stable X A) :
    gap (retract y) (retract z) ≤ gap y z := by
  have h : vol (retract y ⊔ retract z) ≤ vol (retract (y ⊔ z)) :=
    vol_mono (sup_le (monotone_retract le_sup_left) (monotone_retract le_sup_right))
  rw [vol_retract] at h
  rw [gap, gap, vol_retract]
  gcongr

theorem call_retract_le (y z : Stable X A) (s : ℝ) :
    call (retract y) (retract z) s ≤ call y z s := by
  rw [call, ← retract_shift]
  exact gap_retract_le ..

theorem strip_retract {y z : Stable X A} {s : ℝ} (h : Strip y z s) :
    Strip (retract y) (retract z) s := by
  rw [Strip, ← retract_shift, ← retract_shift]
  exact ⟨monotone_retract h.1, monotone_retract h.2⟩

end OAI.NumberTheory.Transcendence.Schanuel.Circuit.Stable

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Phase
section

/-!
# Phase invariance and exact matching

At any state invariant under phase gates, shifted scored diagonals
(score = temperature times log) match exactly: pointwise maxima give
lattice suprema. The reason is a converse to the tropical triangle
inequality: a triple of tropical scalars with tied maximum exponentiates
to side lengths of a genuine triangle. The matched call formula follows
by recentering the scores and taking volumes.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma triangle (a b c : ℝ) (hc : 0 < c)
    (h : a ≤ b + c) (j : b ≤ a + c) (k : c ≤ a + b) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ (a:ℂ) = b * u + c * v := by
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc Real.pi_pos.le
      (f := fun t : ℝ => ‖(a:ℂ) - b * Complex.exp (t * Complex.I)‖) (by fun_prop)
      (show c ∈ _ from ⟨by
        rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith, by linarith⟩, by
        rw [Complex.exp_pi_mul_I, mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_add,
          Complex.norm_real, Real.norm_eq_abs]
        exact k.trans (le_abs_self _)⟩)
  · refine ⟨_, _, Complex.norm_exp_ofReal_mul_I t, ?_, Eq.symm (by
      rw [mul_div_cancel₀ ((a:ℂ) - _) (show (c:ℂ) ≠ 0 by exact_mod_cast hc.ne')]
      exact add_sub_cancel ..)⟩
    beta_reduce at ht
    rw [norm_div, ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, div_self hc.ne']

private lemma triangle_exp (a b c r s t l : ℝ) (hl : 0 < l)
    (h : r + a ≤ max (s + b) (t + c))
    (j : s + b ≤ max (r + a) (t + c))
    (k : t + c ≤ max (r + a) (s + b)) :
    ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      (Real.exp (a/l) : ℂ) =
        Real.exp ((s-r)/l) * ((Real.exp (b/l):ℂ) * u) +
        Real.exp ((t-r)/l) * ((Real.exp (c/l):ℂ) * v) := by
  have m (x y z : ℝ) (g : x ≤ max y z) :
      Real.exp ((x-r)/l) ≤ Real.exp ((y-r)/l) + Real.exp ((z-r)/l) := by
    rcases le_max_iff.mp g with g|g
    · exact le_add_of_le_of_nonneg (by gcongr) (by positivity)
    · exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
  obtain ⟨u,v,hu,hv,e⟩ := triangle _ _ _ (Real.exp_pos _) (m _ _ _ h) (m _ _ _ j) (m _ _ _ k)
  refine ⟨u,v,hu,hv,?_⟩
  rw [add_sub_cancel_left, add_sub_right_comm s, add_sub_right_comm t, add_div, add_div,
    Real.exp_add, Real.exp_add, Complex.ofReal_mul, Complex.ofReal_mul] at e
  rw [e, mul_assoc, mul_assoc]

section

variable {L : Type*} [Lattice L] {H : Type*} [AddCommGroup H] [LinearOrder H]
  [IsOrderedAddMonoid H] [Ledger L H]

/-- A test packages the action on a single phase-invariant state.
Temporary abstraction to enable use of the same argument before taking the
finite-distance part of the ultraproduct. -/
structure Matching (p : ((GateSystem.Gate A A)) → L) : Prop where
  phases (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1) (g : (GateSystem.Gate A A)) :
    p ((GateSystem.seq (phase A f h) g)) = p g
  add (d g h : (GateSystem.Gate A A)) (s t : ℝ)
    (e : ∀ i, d.mat i = (Real.exp (s / w.temp i):ℂ) • g.mat i +
        (Real.exp (t / w.temp i):ℂ) • h.mat i) :
    p d ≤ shift (p g) s ⊔ shift (p h) t

variable {a b c : ∀ i, A i → ℝ} {p : ((GateSystem.Gate A A)) → L}

lemma Matching.third (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b) (hc : Admissible w.U A.toFrame c)
    (r s t : ℝ)
    (h : ∀ i j, r + a i j ≤ max (s + b i j) (t + c i j) ∧
      s + b i j ≤ max (r + a i j) (t + c i j) ∧
      t + c i j ≤ max (r + a i j) (s + b i j)) :
    shift (p (dial A ha)) r ≤ shift (p (dial A hb)) s ⊔ shift (p (dial A hc)) t := by
  choose u v hu hv huv using fun i j => triangle_exp _ _ _ _ _ _ _ (w.temp_pos i)
    (h i j).1 (h i j).2.1 (h i j).2.2
  refine (shift_mono_left r (hp.add _ ((GateSystem.seq (phase A u hu) (dial A hb)))
    ((GateSystem.seq (phase A v hv) (dial A hc))) (s-r) (t-r) ?_)).trans_eq ?_
  · intro i
    simp only [MatrixIso.mat_seq, mat_dial, mat_phase, expDiag, diagonal_mul_diagonal]
    ext j k
    by_cases e : j = k
    · subst k
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq] using huv i j
    · simp [e]
  · beta_reduce
    rw [hp.phases, hp.phases, shift_sup, shift_shift, shift_shift,
      sub_add_cancel, sub_add_cancel]

lemma Matching.mono (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b)
    (r s : ℝ) (h : ∀ i j, r + a i j ≤ s + b i j) :
    shift (p (dial A ha)) r ≤ shift (p (dial A hb)) s := by
  simpa using hp.third ha hb hb r s s fun i j => ⟨by simpa using h i j,
    le_max_right .., le_max_right ..⟩

lemma Matching.join (hp : Matching p) (ha : Admissible w.U A.toFrame a)
    (hb : Admissible w.U A.toFrame b) (hc : Admissible w.U A.toFrame c)
    (r s t : ℝ)
    (h : ∀ i j, r + a i j = max (s + b i j) (t + c i j)) :
    shift (p (dial A ha)) r = shift (p (dial A hb)) s ⊔ shift (p (dial A hc)) t :=
  le_antisymm (hp.third _ _ _ _ _ _ fun i j => by
    rw [h]
    exact ⟨le_rfl, le_max_of_le_left (le_max_left ..), le_max_of_le_left (le_max_right ..)⟩)
    (sup_le (hp.mono _ _ _ _ fun _ _ => by rw [h]; exact le_max_left ..)
      (hp.mono _ _ _ _ fun _ _ => by rw [h]; exact le_max_right ..))
end

section

variable {X : Reg ι} {u : Ultrafilter ι}

lemma Admissible.recenter {s : ∀ i, X i → ℝ} {C : ℝ}
    (h : ∀ᶠ i in u, 𝔼 j, (s i j)^2 ≤ C) :
    ∃ c : ℝ, Tendsto (fun i => 𝔼 j, s i j) u (𝓝 c) ∧
      Admissible u X (fun i j => s i j - c) := by
  have m : ∀ᶠ i in u, |𝔼 j, s i j| ≤ C+1 := by
    filter_upwards [h] with i hi
    calc
      _ ≤ 𝔼 j, |s i j| := Finset.abs_expect_le ..
      _ ≤ 𝔼 j, ((s i j)^2 + 1) := Finset.expect_le_expect fun j _ => by
        rw [← sq_abs]
        nlinarith [sq_nonneg (|s i j| - 1/2)]
      _ ≤ _ := by simpa [Finset.expect_add_distrib]
  obtain ⟨c, _, l⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (fun i => 𝔼 j, s i j))
    (m.mono fun _ hi => abs_le.mp hi)
  change Tendsto _ _ _ at l
  refine ⟨c, l, ?_, 2 * (C + c^2), ?_⟩
  · simpa [Finset.expect_sub_distrib] using l.sub_const c
  · filter_upwards [h] with i hi
    calc
      _ ≤ 𝔼 j, 2 * ((s i j)^2 + c^2) := Finset.expect_le_expect fun j _ => by
        nlinarith [sq_nonneg (s i j + c)]
      _ ≤ _ := by simpa [← Finset.mul_expect, Finset.expect_add_distrib]

lemma Admissible.floor {s} (h : Admissible u X.toFrame s) (r : ℝ) :
    ∃ c : ℝ, Tendsto (fun i => 𝔼 j, max (s i j) r) u (𝓝 c) ∧
      Admissible u X (fun i j => max (s i j) r - c) := by
  obtain ⟨C,b⟩ := h.bdd
  apply recenter (C := C + r^2)
  filter_upwards [b] with i hi
  calc
    _ ≤ 𝔼 j, ((s i j)^2 + r^2) := Finset.expect_le_expect fun j _ => by
      rcases max_choice (s i j) r with e|e <;> rw [e] <;> nlinarith
    _ ≤ _ := by simpa [Finset.expect_add_distrib]

lemma Admissible.zero (F : Filter ι) (X : Frame ι) : Admissible F X 0 :=
  ⟨by simpa using tendsto_const_nhds, 0, by simp⟩

lemma dial_zero (A : ThermalReg w) : dial A (.zero _ _) = (idG : (GateSystem.Gate A A)) := by
  apply ext; funext i; simp [expDiag]

end

section

variable {L : Type*} [Lattice L] {H : Type*} [AddCommGroup H] [LinearOrder H]
  [IsOrderedAddMonoid H] [Ledger L H]
  {p : ((GateSystem.Gate A A)) → L}

lemma Matching.floor (hp : Matching p)
    {s} (h : Admissible w.U A.toFrame s) (r : ℝ) :
    ∃ (c : ℝ) (k : Admissible w.U A.toFrame (fun i j => max (s i j) r - c)),
      Tendsto (fun i => 𝔼 j, max (s i j - r) 0) w.U (𝓝 (c-r)) ∧
      p (dial A h) ⊔ shift (p idG) r = shift (p (dial A k)) c := by
  obtain ⟨c, l, k⟩ := h.floor r
  refine ⟨c, k, (l.sub_const r).congr ?_, ?_⟩
  · intro i
    simp only [show ∀ t : ℝ, max (t-r) 0 = max t r - r from fun t => by
      rw [← max_sub_sub_right, sub_self]]
    simp [Finset.expect_sub_distrib]
  · simpa only [shift_zero, dial_zero] using
      (hp.join k h (.zero _ _) c 0 r (by simp)).symm

end

section
variable {X : ThermalReg w → Type*}

/-- Phase invariance. -/
def PhaseInvariant [Wiring X] (x : X A) : Prop :=
  ∀ (f : ∀ i, A i → ℂ) (h : ∀ i j, ‖f i j‖ = 1), run (phase A f h) x = x

variable [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)] {x : X A}

lemma PhaseInvariant.matching (hx : PhaseInvariant x) (hs : SpanLaw X) :
    Matching (fun g => run g x) where
  phases _ _ _ := by rw [run_seq, hx]
  add _ _ _ _ _ e := hs.two _ _ _ _ _
    (.of_forall fun i => ⟨_, _, by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)], by rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)], e i⟩) _

lemma PhaseInvariant.call_of_span (hx : PhaseInvariant x) (hs : SpanLaw X)
    (hv : ∀ (g : (GateSystem.Gate A A)), vol (run g x) = vol x)
    {s} (h : Admissible w.U A.toFrame s) (r : ℝ) :
    Tendsto (fun i => 𝔼 j, max (s i j - r) 0) w.U (𝓝 (call x (run (dial A h) x) r)) := by
  obtain ⟨c,k,l,e⟩ := (hx.matching hs).floor h r
  rw [run_id] at e
  rwa [call, gap, e, vol_shift, hv, vol_shift, add_sub_add_left_eq_sub]

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws
section

/-!
# Span and origin laws for gate actions

The two basic laws of the action packaged as a mixin, for use together
with `LatticeAction` and `Anchor`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}
open LatticeAction

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]

section

variable {X} [LatticeAction X] {o : ∀ a, X a}

lemma OriginLaw.tight_self (ho : OriginLaw X o) (d : (GateSystem.Gate A A))
    (h : Tight w.U w.temp d.mat) : run d (o A) = o A :=
  eq_of_le_of_vol (ho.tight d h) (vol_run _ _).symm.le

lemma OriginLaw.phaseInvariant (ho : OriginLaw X o) (A : ThermalReg w) : PhaseInvariant (o A) :=
  fun _ h => ho.tight_self _ (.unitary _ _ (phase_rot _ _ h))

lemma OriginLaw.perm (ho : OriginLaw X o) (e : ∀ i, A i ≃ B i) :
    run (MatrixIso.perm (Y := B) e) (o A) = o B := by
  apply le_antisymm
  · exact ho.tight _ (.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun _ => Equiv.norm_pmat_le _))
  · rw [← le_run (invG (MatrixIso.perm (X := A) (Y := B) e)), run_inv]
    exact ho.tight _ (.of_norm_le (fun i => (w.temp_pos i).le)
      (.of_forall fun _ => Equiv.norm_pmat_le _))

lemma card_eq (d : (GateSystem.Gate A B)) (i) : Fintype.card (A i) = Fintype.card (B i) :=
  Matrix.square_of_invertible _ _ (d.backward i) (d.forward i)

lemma OriginLaw.of_tight (ho : OriginLaw X o) (d : (GateSystem.Gate A B))
    (h : Tight w.U w.temp d.mat) : run d (o A) = o B :=
  eq_of_le_of_vol (ho.tight d h) (by
    rw [vol_run, ← ho.perm (A := A) (fun i => Fintype.equivOfCardEq (d.card_eq i)), vol_run])

end

variable [∀ a, MetricSpace (X a)] [Anchor X]

class Gallery : Prop where
  span : SpanLaw X
  origin : OriginLaw X basePt

variable [Gallery X]

section
variable {X}

lemma run_congr (d e : (GateSystem.Gate A B))
    (h : ∀ᶠ i in w.U, d.mat i = e.mat i) (x : X A) :
    run d x = run e x :=
  Gallery.span.congr _ _ h _

lemma PhaseInvariant.call [LatticeAction X] {x : X A} (hx : PhaseInvariant x)
    {s} (h : Admissible w.U A.toFrame s) (r : ℝ) :
    Tendsto (fun i => 𝔼 j, max (s i j - r) 0) w.U (𝓝 (call x (run (dial A h) x) r)) :=
  hx.call_of_span Gallery.span (fun _ => vol_run ..) h r

end

variable [LatticeAction X]

lemma run_base_of_tight (d : (GateSystem.Gate A B))
    (h : Tight w.U w.temp d.mat) :
    run d (basePt A) = (basePt B : X B) :=
  Gallery.origin.of_tight d h

lemma run_perm_base (e : ∀ i, A i ≃ B i) :
    run (perm (X := A) e) (basePt A) = (basePt B : X B) :=
  Gallery.origin.perm e

lemma run_unitary_base (M : Mats A.toFrame A) (h) :
    run (unitary A M h) (basePt A) = (basePt A : X A) :=
  run_base_of_tight X _ (.unitary _ _ h)

lemma phaseInvariant_base (A : ThermalReg w) : PhaseInvariant (basePt A : X A) :=
  Gallery.origin.phaseInvariant A

lemma strip_base (d : (GateSystem.Gate A B)) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / w.temp i))
    (k : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, ‖d.back i‖ ≤ Real.exp ((r + ε) / w.temp i)) :
    Strip (run d (basePt A)) (basePt B : X B) r := by
  refine ⟨Gallery.origin d r h, ?_⟩
  rw [← le_run (invG d), run_shift, run_inv]
  exact Gallery.origin (invG d) r k

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Drift
section

/-!
# Exact and upper bounds for the drift
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

/-- Exact distance formula for phase-invariant states under diagonals. -/
def DiagonalLaw (X : ThermalReg w → Type*) [Wiring X] [∀ a, MetricSpace (X a)] : Prop :=
  ∀ {A : ThermalReg w} {x : X A}, PhaseInvariant x →
    ∀ {s} (h : Admissible w.U A.toFrame s),
      (∃ C : ℝ, ∀ᶠ i in w.U, 𝔼 j, (s i j)^4 ≤ C) →
      Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 (dist x (run (dial A h) x)^2))

lemma invG_dial (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s) :
    invG (A := A) (B := A) (dial A h : (GateSystem.Gate A A)) = dial A h.neg :=
  ext rfl

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]

section

variable {X} {x : X A}

omit [∀ a, MetricSpace (X a)] [∀ a, Priced (X a)] in
lemma PhaseInvariant.hinges (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s) :
    HingeLaw w.U s (ShiftedLattice.call x (run (dial A h) x)) ∧
      HingeLaw w.U (-s) (ShiftedLattice.call (run (dial A h) x) x) := by
  refine ⟨⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h, h.bdd⟩, ?_⟩
  rw [← LatticeAction.call_run (invG (A := A) (B := A) (dial A h : (GateSystem.Gate A A))), run_inv, invG_dial]
  exact ⟨hx.call_of_span sp (fun _ => LatticeAction.vol_run ..) h.neg, h.neg.bdd⟩

lemma PhaseInvariant.dist_sq_le_of_span (hx : PhaseInvariant x) (sp : SpanLaw X)
    {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  (hx.hinges sp h).1.dist_sq_le (hx.hinges sp h).2 b

end

variable [Anchor X] [Gallery X]

lemma dialLaw : DiagonalLaw X := fun hx _ h =>
  (hx.hinges Gallery.span h).1.tendsto_dist_sq (hx.hinges Gallery.span h).2

lemma dialLaw_core [IsometricGates X] [∀ a, CAT.Space (X a)] : DiagonalLaw (CoreState X) := by
  intro A x hx s h
  have hx' : PhaseInvariant x.val := fun _ _ => congrArg CoreState.val (hx _ _)
  exact dialLaw X hx' h

variable {X}

lemma PhaseInvariant.dist_sq_le {x : X A} (hx : PhaseInvariant x) {s} (h : Admissible w.U A.toFrame s)
    {C : ℝ} (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in w.U, 𝔼 j, (s i j)^2 ≤ C + ε) :
    dist x (run (dial A h) x)^2 ≤ C :=
  hx.dist_sq_le_of_span Gallery.span h b

lemma dist_base_stave (d : (GateSystem.Gate A A)) (M : Mats A.toFrame A)
    (s : ∀ i, Spectrum.LogSVD (M i))
    (h : Admissible w.U A.toFrame (fun i j => w.temp i * (s i).pitch j))
    (e : ∀ᶠ i in w.U, d.mat i = M i) :
    dist (basePt A : X A) (run d (basePt A)) = dist (basePt A : X A) (run (dial A h) (basePt A)) := by
  let : IsometricGates X := LatticeAction.rig
  rw [run_congr d (ofStave A M s h) e, splitStave A M s h _ (mat_ofStave ..),
    run_seq, run_seq]
  unfold leftStave rightStave
  rw [run_unitary_base]
  nth_rw 1 [← run_unitary_base X (fun i => (s i).left) (fun i => (s i).left_mul)]
  rw [dist_run]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Stabilization
section

/-!
# Gate laws persist in stabilization
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

universe v

variable (X : ThermalReg w → Type v) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]
    [∀ a, CAT.Space (X a)] [Anchor X] [Gallery X] [Stabilize.{1,v}]

instance : Gallery (Stable X) where
  span := by
    intro A B d g h k r s t hm x
    rw [← shift_zero (run d x)]
    refine Stable.shift_run_le_sup3 d g h k _ _ _ _ ?_ x
    intro C y
    rw [shift_zero]
    refine Gallery.span _ _ _ _ _ _ _ ?_ y
    filter_upwards [hm] with i hi
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := hi
    exact ⟨a,b,c,ha,hb,hc, by simp only [MatrixIso.mat_par, e, add_kronecker, smul_kronecker]⟩
  origin := by
    intro A B d r h
    rw [← Stable.pure_basePt, ← Stable.pure_basePt (A := B),
      ← Stable.pure_run, ← Stable.pure_shift, Stable.pure_le]
    exact Gallery.origin d r h

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Perturbation
section

/-!
# Small perturbations

Perturbations tiny in operator norm, or small-support perturbations
fixing the base point.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma two_le (ε : ℝ) (h : 0 < ε) :
    ∀ᶠ i in w.U, 2 ≤ Real.exp (ε / w.temp i) := by
  filter_upwards [w.eps_lim.eventually (ge_mem_nhds h)] with i hi
  have := (one_le_div (w.temp_pos i)).mpr ((w.temp_le i).trans hi)
  linarith [Real.add_one_le_exp (ε / w.temp i)]

private lemma correction (A : ThermalReg w) (m : Mats A.toFrame A)
    (h : ∀ᶠ i in w.U, ‖m i‖ ≤ 1 / 2) :
    ∃ d : (GateSystem.Gate A A), Tight w.U w.temp d.mat ∧ ∀ᶠ i in w.U, d.mat i = 1 - m i := by
  let b i := if ‖m i‖ ≤ 1 / 2 then m i else 0
  have hb i : ‖b i‖ ≤ 1 / 2 := by unfold b; split <;> simp_all
  let f : Mats A.toFrame A := fun i => 1 - b i
  let g : Mats A.toFrame A := fun i => Ring.inverse (f i)
  have fg i : f i * g i = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one ((hb i).trans_lt (by norm_num)))
  have ft : Tight w.U w.temp f := fun ε he =>
    (two_le ε he).mono fun i hi =>
      (norm_sub_le ..).trans ((add_le_add l2_opNorm_one_le (hb i)).trans (by linarith))
  have gt : Tight w.U w.temp g := by
    intro ε he
    filter_upwards [two_le ε he] with i hi
    have e : g i = 1 + b i * g i :=
      sub_eq_iff_eq_add.mp (by simpa [f, sub_mul] using fg i)
    have q : ‖g i‖ ≤ 1 + 1/2 * ‖g i‖ := by
      conv_lhs => rw [e]
      exact (norm_add_le ..).trans (add_le_add l2_opNorm_one_le
        ((norm_mul_le ..).trans (by gcongr; exact hb i)))
    linarith
  exact ⟨⟨f, g, .tight fg (fun i => mul_eq_one_comm.mp (fg i)) ft gt⟩, ft,
    h.mono fun i hi => congrArg (1 - ·) (ite_eq_left hi)⟩

open LatticeAction

variable {X : ThermalReg w → Type*} [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [Anchor X] [Gallery X] {r : ℝ} {x : X A}

lemma fixes (d g h : (GateSystem.Gate A A))
    (e : ∀ᶠ i in w.U,
      d.mat i - 1 = (Real.exp (-(2*r)/w.temp i):ℂ) • (g.mat i - h.mat i))
    (hg : run g (basePt A) = (basePt A : X A))
    (hh : run h (basePt A) = (basePt A : X A))
    (hx : Strip x (basePt A) r) :
    run d x = x := by
  have m (k : (GateSystem.Gate A A)) (hk : run k (basePt A) = (basePt A : X A)) :
      shift (run k x) (-(2*r)) ≤ x := by
    have q := (le_run k _ _).mpr hx.1
    rw [run_shift, hk] at q
    have q' := q.trans (shift_mono_left _ hx.2)
    simpa [shift_shift, ← two_mul] using shift_mono_left (-(2*r)) q'
  apply eq_of_le_of_vol _ (vol_run _ _).ge
  refine (Gallery.span d idG g h 0 (-(2*r)) (-(2*r)) ?_ x).trans
    (sup_le (sup_le (by rw [shift_zero]; exact (run_id x).le) (m _ hg)) (m _ hh))
  filter_upwards [e] with i hi
  have n : ‖(Real.exp (-(2*r)/w.temp i):ℂ)‖ ≤ _ :=
    le_of_eq (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  refine ⟨1, _, -(Real.exp (-(2*r)/w.temp i):ℂ), by simp, n, by rwa [norm_neg], ?_⟩
  rw [sub_eq_iff_eq_add.mp hi, one_smul, neg_smul, smul_sub]
  abel

lemma run_of_close (d : (GateSystem.Gate A A))
    (h : ∀ᶠ i in w.U, ‖d.mat i - 1‖ ≤ Real.exp (-(2*r)/w.temp i))
    (hx : Strip x (basePt A) r) :
    run d x = x := by
  let a i := (Real.exp (-(2*r)/w.temp i):ℂ)
  let m : Mats A.toFrame A := fun i => (1/2 / a i) • (d.mat i - 1)
  have ne i : a i ≠ 0 := by unfold a; exact_mod_cast (Real.exp_pos _).ne'
  have b : ∀ᶠ i in w.U, ‖m i‖ ≤ 1/2 := by
    filter_upwards [h] with i hi
    unfold m a
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), norm_div, norm_one, Complex.norm_ofNat]
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
    gcongr
  obtain ⟨g,t,e⟩ := correction A (-m) (by simpa using b)
  obtain ⟨k,u,f⟩ := correction A m b
  refine fixes d g k ?_ (run_base_of_tight _ _ t) (run_base_of_tight _ _ u) hx
  filter_upwards [e,f] with i hi hj
  rw [hi, hj, Pi.neg_apply, sub_neg_eq_add,
    show 1 + m i - (1 - m i) = m i + m i by abel]
  unfold m
  rw [← add_smul, smul_smul, ← add_div, add_halves,
    show _ * (1 / a i) = 1 from mul_one_div_cancel (ne i), one_smul]

variable [∀ a, Priced (X a)]

lemma run_of_sparse (d : (GateSystem.Gate A A)) (hd : run d (basePt A) = (basePt A : X A))
    (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)]
    (hp : Tendsto (fun i => (Fintype.card {x // p i x} : ℝ) / Fintype.card (A i)) w.U (𝓝 0))
    (e : ∀ᶠ i in w.U, ∀ j k, ¬ p i j → (d.mat i - 1) k j = 0) (x : X A) :
    run d x = x := by
  let : IsometricGates X := LatticeAction.rig
  have l := tendsto_clip x (basePt A)
  refine tendsto_nhds_unique ((continuous_run d).continuousAt.tendsto.comp l)
    (l.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  apply Eq.symm
  let s i j := if p i j then 2*r else 0
  have L (c : ℝ) : Tendsto (fun i => 𝔼 j, if p i j then c else 0) w.U (𝓝 0) := by
    simpa [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, Fintype.card_subtype,
      div_mul_eq_mul_div] using hp.mul_const c
  have L2 : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 0) := by
    simpa [s, apply_ite (· ^ 2)] using L ((2*r)^2)
  have h : Admissible w.U A.toFrame s :=
    ⟨L _, 1, L2.eventually (ge_mem_nhds zero_lt_one)⟩
  have f : run (dial A h) (basePt A) = (basePt A : X A) := by
    have m := (phaseInvariant_base X A).dist_sq_le h (C := 0) fun ε hε =>
      L2.eventually (ge_mem_nhds (by simpa))
    exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (m.antisymm (sq_nonneg _)))).symm
  refine fixes d ((GateSystem.seq (dial A h : MatrixIso A A) d)) _ ?_ ?_ f (clip_strip _ _ hr)
  · filter_upwards [e] with i hi
    rw [show _ - (dial A h).mat i = (d.mat i - 1) * (dial A h).mat i by rw [MatrixIso.mat_seq, sub_mul, one_mul],
      mat_dial, expDiag]
    ext k j
    rw [Matrix.smul_apply, mul_diagonal, smul_eq_mul, mul_left_comm]
    by_cases u : p i j
    · rw [show s i j = 2*r from ite_eq_left u, ← Complex.ofReal_mul,
        ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]
    · rw [hi j k u, zero_mul]
  · rw [run_seq, f, hd]

lemma perm_small (e : ∀ i, A i ≃ A i)
    (h : Tendsto (fun i => (Fintype.card {x // e i x ≠ x} : ℝ) / Fintype.card (A i)) w.U (𝓝 0))
    (x : X A) : run (perm (Y := A) e) x = x := by
  refine run_of_sparse _ (run_perm_base X _) _ h (.of_forall fun i j k ne => ?_) _
  have : e i j = j := not_not.mp ne
  simp [Equiv.pmat_apply', this, Matrix.one_apply]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sector
section

/-!
## Tagged sectors

Volume of a generator split into sectors adds up to a specific entropy
correction (MH §B1). This uses exact direct sum at finite hub: the
sectors must really be tagged at all sites. Here we detect tags simply
on the support of the matrix. We specialize to the convenient
`Gen.sigma` construction.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Tensor.Flat ThermalPrice Filter Topology Function
open scoped Classical

def VolumeData.band (b : VolumeData) (s : Finset ℝ) (h : ℝ) : ℝ :=
  Tensor.Flat.width (insert (b.hub h) (s.image wall)) + b.t / 2

namespace VolumeData

variable (b : VolumeData) {s : Finset ℝ} (hs : s.Nonempty)
include hs

lemma band_pos (h : ℝ) : 0 < b.band s h := add_pos_of_nonneg_of_pos (width_insert_wall_nonneg hs _) (half_pos b.tpos)

lemma tends_band_gap :
    Tendsto (fun h => b.band s h - (h + b.t / 2)) atTop (𝓝 (Tensor.Flat.width (s.image wall) / 2)) := by
  simpa only [band, hub, add_sub_add_right_eq_sub] using b.side.tends_hub_width hs

lemma tends_band : Tendsto (b.band s) atTop atTop := by
  have ht : Tendsto (fun h => h + b.t / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [sub_add_cancel] using (b.tends_band_gap hs).add_atTop ht

end VolumeData

namespace Gen

variable {X I : Type} {A : I → Type}

/-- Labels for registering sectors. Tag separation only on actual support.
No dummy origin required among the tag sites. -/
structure Tagged (g : Gen X) (s : Finset ℝ) (label : X → I) : Prop where
  nonempty : s.Nonempty
  supp : g.portLayout.net.supp ⊆ s
  sep : ∀ y ∈ s, ∀ ⦃x x' p q⦄, g.portLayout.net.rel y p q →
    g.mat x p ≠ 0 → g.mat x' q ≠ 0 → label x = label x'

abbrev slice (g : Gen X) (e : Sigma A ≃ X) (i : I) : Gen (A i) :=
  g.rows (fun x => e ⟨i, x⟩) (fun _ _ h => by simpa using e.injective h)

namespace Tagged

variable {g : Gen X} {s : Finset ℝ} {e : Sigma A ≃ X}
  (tag : g.Tagged s (fun x => (e.symm x).1))

private def cut (g : Gen X) (e : Sigma A ≃ X) (i : I) (x : X × g.portLayout.port) : ℂ :=
  if (e.symm x.1).1 = i then g.mat x.1 x.2 else 0

private lemma of_cut {i : I} {x} (h : cut g e i x ≠ 0) :
    (e.symm x.1).1 = i ∧ g.mat x.1 x.2 ≠ 0 := by
  unfold cut at h
  split at h
  · exact ⟨‹_›, h⟩
  · exact False.elim (h rfl)

private lemma cut_price [Finite X] [Nonempty X] (i : I) [Finite (A i)]
    (b : VolumeData) (h : ℝ) :
    b.price.ρ (g.portLayout.scene (b.hub h) X) (cut g e i) = (g.slice e i).face b h := by
  let f : A i × g.portLayout.port → X × g.portLayout.port :=
    Prod.map (fun x => e ⟨i,x⟩) id
  have hz (z) (hn : z ∉ Set.range f) : cut g e i z = 0 := by
    by_contra hh
    obtain ⟨rfl,_⟩ := of_cut hh
    exact hn ⟨((e.symm z.1).2, z.2), Prod.ext (e.apply_symm_apply _) rfl⟩
  rcases isEmpty_or_nonempty (A i) with he | hn
  · rw [face_empty, show cut g e i = 0 from funext fun z => hz z (by simp),
      Thermal.zero]
  have he : vec (g.slice e i).mat = cut g e i ∘ f := by
    ext ⟨x,p⟩
    simp only [comp_apply, f, Prod.map_apply, id_eq, cut, Equiv.symm_apply_apply, ↓reduceIte]
    rfl
  rw [face_eq, he]
  symm
  refine b.price.pull_eq ?_ ?_ _ hz
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨fun h => congrArg (fun z => e ⟨i,z⟩) (r h), t⟩
  · exact Injective.prodMap (fun _ _ h => by simpa using e.injective h) injective_id

include tag
private lemma scene_supp (p : Plane) :
    (g.portLayout.scene p X).supp ⊆ (↑(insert p (s.image wall)) : Set Plane) := by
  push_cast
  apply (Layout.supp_prod ..).trans
  refine Set.union_subset (fun a ha => .inl (Layout.supp_atom _ _ ha)) ?_
  rw [PortLayout.bank, Layout.supp_map]
  exact fun _ ha => .inr (Set.image_mono tag.supp ha)

private lemma block (p : Plane) :
    Profile.Block (insert p (s.image wall)) (g.portLayout.scene p X) (cut g e) := by
  intro a ha i j x y r hx hy
  obtain ⟨rfl, hhx⟩ := of_cut hx
  obtain ⟨rfl, hhy⟩ := of_cut hy
  rcases Finset.mem_insert.mp ha with he | ha
  · rw [r.1 he]
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  exact tag.sep z hz ((PortLayout.bank_rel_wall ..).mp r.2) hhx hhy

variable [Fintype I] [Fintype X] [∀ i, Fintype (A i)]

theorem face (b : VolumeData) (h : ℝ) :
    g.face b h ^ (b.band s h)⁻¹ =
      ∑ i, (g.slice e i).face b h ^ (b.band s h)⁻¹ := by
  rcases isEmpty_or_nonempty X with he | hn
  · have : ∀ i, IsEmpty (A i) := fun i => ⟨fun x => isEmptyElim (e ⟨i,x⟩)⟩
    simp [face_empty, Real.zero_rpow, (b.band_pos tag.nonempty h).ne']
  have he : vec g.mat = ∑ i, cut g e i := by
    ext ⟨x,p⟩
    simp [vec, cut]
  rw [face_eq, he, VolumeData.band,
    b.price.direct (block tag _) (by simp) (scene_supp tag _)]
  simp only [cut_price]

theorem total (b : VolumeData) :
    g.total b = ∑ i, (g.slice e i).total b +
      Tensor.Flat.width (s.image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  apply tendsto_nhds_unique (g.tends_total b)
  apply SumAsymptotics.tends (fun i => Nat.cast_nonneg _) _
    (fun i => (g.slice e i).tends_fee b)
    (b.tends_band_gap tag.nonempty) (b.tends_band tag.nonempty)
  · refine .of_forall (fun h => ?_)
    simp only [fee_mass _ _ _ (b.band_pos tag.nonempty h)]
    exact tag.face b h
  · rw [← Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum]

end Tagged

/-- Embedding of port layouts registering the same generator. -/
structure Injection (g g' : Gen X) where
  map : g.portLayout.port → g'.portLayout.port
  loc : g.portLayout.net.Local g'.portLayout.net map
  inj : Injective map
  eq : ∀ x p, g'.mat x (map p) = g.mat x p
  zero : ∀ x, ∀ p ∉ Set.range map, g'.mat x p = 0

namespace Injection

variable [Fintype X] {g g' : Gen X} (u : Injection g g') (b : VolumeData)
include u

theorem face (h : ℝ) : g'.face b h = g.face b h := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [face_empty, face_empty]
  have e : vec g.mat = vec g'.mat ∘ Prod.map id u.map :=
    funext (fun _ => (u.eq _ _).symm)
  rw [face_eq, face_eq, e]
  symm
  refine b.price.pull_eq ?_ (injective_id.prodMap u.inj) _ ?_
  · rintro _ _ _ ⟨r,t⟩
    exact ⟨r, (PortLayout.bank_rel ..).mpr (fun y hy =>
      u.loc _ ((PortLayout.bank_rel ..).mp t y hy))⟩
  · rintro ⟨x,p⟩ hz
    exact u.zero x p (by rintro ⟨q,rfl⟩; exact hz ⟨(x,q), rfl⟩)

theorem fee (h : ℝ) : g'.fee b h = g.fee b h := by
  rw [Gen.fee, Gen.fee, u.face]

theorem vol : g'.vol b = g.vol b := by simp only [Gen.vol, u.fee]

theorem total : g'.total b = g.total b := by rw [Gen.total, Gen.total, u.vol]

end Injection

variable [Fintype I] [Nonempty I] (g : ∀ i, Gen (A i))

def injectSigma (i : I) : Injection (g i) ((sigma g).slice (Equiv.refl _) i) where
  map := PortLayout.tag (fun i => (g i).portLayout) i
  loc := by intro _ _ _ r; exact (PortLayout.tag_rel ..).mpr r
  inj := PortLayout.tag_injective ..
  eq := sigma_mat_tag g i
  zero := sigma_mat_eq_zero g i

abbrev tagSites : Finset ℝ := PortLayout.tagSites (fun i => (g i).portLayout)

theorem tagged_sigma : Tagged (sigma g) (tagSites g) Sigma.fst where
  nonempty := ⟨_, PortLayout.zero_mem_tagSites _⟩
  supp := fun _ h => PortLayout.sites_sigma_subset _
    ((PortLayout.mem_sites ..).mpr (.inr h))
  sep := by
    rintro y hy ⟨i,x⟩ ⟨j,z⟩ p q r hx hz
    obtain ⟨p,rfl⟩ := not_not.mp (fun h => hx (sigma_mat_eq_zero g i x p h))
    obtain ⟨q,rfl⟩ := not_not.mp (fun h => hz (sigma_mat_eq_zero g j z q h))
    exact PortLayout.tag_sector _ hy r

variable [∀ i, Fintype (A i)] (b : VolumeData)

theorem face_sigma (h : ℝ) :
    (sigma g).face b h ^ (b.band (tagSites g) h)⁻¹ =
      ∑ i, (g i).face b h ^ (b.band (tagSites g) h)⁻¹ := by
  rw [Tagged.face (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).face]

theorem total_sigma :
    (sigma g).total b = ∑ i, (g i).total b +
      Tensor.Flat.width ((tagSites g).image wall) / 2 * SumAsymptotics.income (fun i => Fintype.card (A i)) := by
  rw [Tagged.total (e := Equiv.refl _) (tagged_sigma g)]
  simp only [(injectSigma g _).total]

theorem total_sigma_ge : ∑ i, (g i).total b ≤ (sigma g).total b := by
  rw [total_sigma]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg width_wall_nonneg (by norm_num))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)))

theorem total_sigma_le {r : ℝ} (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (sigma g).total b ≤ ∑ i, (g i).total b +
      (∑ i, (Fintype.card (A i) : ℝ)) * r * Real.log (Fintype.card I) := by
  rw [total_sigma, mul_comm _ r, mul_assoc r]
  have hr0 : 0 ≤ r := le_trans (PortLayout.rad_nonneg _) (hr (Classical.ofNonempty))
  apply add_le_add_right
  refine mul_le_mul ?_ (SumAsymptotics.income_le (fun i => Nat.cast_nonneg _))
    (SumAsymptotics.income_nonneg (fun _ => Nat.cast_nonneg _)) hr0
  rw [div_le_iff₀ (by norm_num), mul_comm]
  apply width_wall_le_twice hr0
  intro y hy
  obtain ⟨i,hi⟩ := (PortLayout.mem_tagSites ..).mp hy
  exact ((g i).portLayout.le_rad hi).trans (hr i)

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker
local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype
variable {X Y : Type}

namespace Sail

variable (p q : PP X)

/-- Conditioning rows on the original column index. -/
abbrev condRows : Matrix p.K p.portLayout.port ℂ := p.cond.mat

/-- Output block. -/
def out : Matrix X p.portLayout.port ℂ := p.gen.mat.submatrix Sum.inr id

lemma blocks : p.gen.mat = fromRows (condRows p) (out p) := by
  ext (_|_) <;> rfl

lemma sol_iff (v : p.portLayout.port → ℂ) (x : X → ℂ) :
    p.Sol v x ↔ condRows p *ᵥ v = 0 ∧ out p *ᵥ v = x := by
  rw [PP.Sol, blocks, fromRows_mulVec]
  exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun h => by rw [h.1,h.2]; rfl⟩

/-- Output signal of p embedded in rows of q. -/
def carry : Matrix (q.K ⊕ X) p.portLayout.port ℂ := fromRows 0 (out p)

/-- The correction term: the difference of the two matrices vanishes
on the kernel of the conditioning rows, so factors through them. -/
lemma correction [Fintype X] [DecidableEq X] {E} (h : p.Action q 1 E) :
    ∃ C : Matrix (q.K ⊕ X) p.K ℂ,
      q.gen.mat * E = carry p q + C * condRows p := by
  let T := q.gen.mat * E - carry p q
  have zero (v) (hv : condRows p *ᵥ v = 0) : T *ᵥ v = 0 := by
    have hs := h ((sol_iff ..).mpr ⟨hv,rfl⟩)
    rw [one_mulVec, PP.Sol] at hs
    dsimp only [T]
    rw [sub_mulVec, sub_eq_zero, ← mulVec_mulVec, hs,
      carry, fromRows_mulVec, zero_mulVec, PP.pad]
  obtain ⟨R,hR⟩ := (condRows p).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr p.cond.surj)
  suffices T = (T * LinearMap.toMatrix' R) * condRows p from
    ⟨_,sub_eq_iff_eq_add'.mp this⟩
  apply ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  apply zero
  rw [mulVec_sub,sub_eq_zero]
  exact (LinearMap.congr_fun hR _).symm

abbrev legs (b : Bool) : PortLayout := Bool.rec (motive := fun _ => PortLayout) p.portLayout q.portLayout b

/-- Port layout and rows for our disk family. -/
abbrev portLayout := PortLayout.sigma (legs p q)
abbrev Rows := p.K ⊕ q.K ⊕ X

lemma rad_le :
    (portLayout p q).rad ≤ p.portLayout.rad + q.portLayout.rad := by
  apply PortLayout.rad_sigma_le
  rintro (_|_)
  · exact le_add_of_nonneg_right q.portLayout.rad_nonneg
  · exact le_add_of_nonneg_left p.portLayout.rad_nonneg

abbrev L : Matrix p.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) false
abbrev R : Matrix q.portLayout.port (portLayout p q).port ℂ := PortLayout.tagOut (legs p q) true

/-- Our disk family. -/
def matrix (z : ℂ) : Matrix (Rows p q) (portLayout p q).port ℂ :=
  fromRows (condRows p * L p q)
    (fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)))

lemma diff_matrix (i j) :
    Differentiable ℂ (fun z => matrix p q z i j) := by
  rcases i with i|(i|i)
  · exact differentiable_const _
  · exact differentiable_const _
  · change Differentiable ℂ (fun z : ℂ => (out p * L p q) i j + z • ((out q * R p q) i j))
    fun_prop

private lemma can_tag (vl : p.portLayout.port → ℂ) (vr : q.portLayout.port → ℂ) :
    ∃ v, L p q *ᵥ v = vl ∧ R p q *ᵥ v = vr := by
  refine ⟨PortLayout.tagIn (legs p q) false *ᵥ vl + PortLayout.tagIn (legs p q) true *ᵥ vr, ?_, ?_⟩
  · rw [L, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, add_zero]
  · rw [R, mulVec_add, mulVec_mulVec, mulVec_mulVec, PortLayout.tagOut_tagIn,
      PortLayout.tagOut_tagIn_zero _ (by decide), one_mulVec, zero_mulVec, zero_add]

private lemma can_emit (a : p.K → ℂ) (x : X → ℂ) :
    ∃ v, condRows p *ᵥ v = a ∧ out p *ᵥ v = x := by
  obtain ⟨v,hv⟩ := p.gen.surj (Sum.elim a x)
  rw [blocks,fromRows_mulVec] at hv
  exact ⟨v,funext fun i => congrFun hv (.inl i),funext fun i => congrFun hv (.inr i)⟩

lemma surj_matrix (z : ℂ) : Surj (matrix p q z) := fun y => by
  obtain ⟨vl,hpl,hx⟩ := can_emit p (y ∘ Sum.inl) (y ∘ Sum.inr ∘ Sum.inr)
  obtain ⟨vr,hqr,hzero⟩ := can_emit q (y ∘ Sum.inr ∘ Sum.inl) 0
  obtain ⟨v,hl,hr⟩ := can_tag p q vl vr
  refine ⟨v,?_⟩
  simp only [matrix, fromRows_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, hl, hr,
    hpl, hqr, hx, hzero, smul_zero, add_zero]
  ext (_|(_|_)) <;> rfl

abbrev family (z : ℂ) : Gen (Rows p q) where
  portLayout := portLayout p q
  mat := matrix p q z
  surj := surj_matrix p q z

end Sail

namespace Gen

variable (g : Gen X) (h : Gen Y)

abbrev duetLegs (b : Bool) : PortLayout :=
  Bool.rec (motive := fun _ => PortLayout) g.portLayout h.portLayout b

abbrev duetPart (b : Bool) : Gen (bif b then Y else X) where
  portLayout := duetLegs g h b
  mat := Bool.rec (motive := fun b =>
    Matrix (bif b then Y else X) (duetLegs g h b).port ℂ) g.mat h.mat b
  surj := by cases b; exact g.surj; exact h.surj

/-- Tagged sum of generators, with port layout determined (definitionally)
by just the two port layouts. -/
abbrev duet : Gen (X ⊕ Y) :=
  (sigma (duetPart g h)).rows _ (Equiv.sumEquivSigmaBool X Y).injective

lemma duet_mat :
    (g.duet h).mat =
      fromRows (g.mat * PortLayout.tagOut (duetLegs g h) false)
        (h.mat * PortLayout.tagOut (duetLegs g h) true) := by
  apply ext_of_mulVec_single
  intro v
  rw [fromRows_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    PortLayout.tagOut_mulVec, PortLayout.tagOut_mulVec]
  ext (x|y)
  · exact sigmaMat_mulVec (duetPart g h) _ false x
  · exact sigmaMat_mulVec (duetPart g h) _ true y

end Gen

namespace Sail

variable (p q : PP X)

def zeroReorder : Rows p q ≃ (p.K ⊕ X) ⊕ q.K :=
  ((Equiv.refl _).sumCongr (Equiv.sumComm ..)).trans (Equiv.sumAssoc ..).symm

lemma family_zero :
    family p q 0 =
      (p.gen.duet q.cond).rows _ (zeroReorder p q).injective := by
  unfold family Gen.rows
  congr 1
  rw [Gen.duet_mat, matrix, zero_smul, add_zero]
  ext (_|(_|_)) <;> rfl

/-- The other tagged sum. -/
abbrev tip : Gen (Rows p q) :=
  p.cond.duet q.gen

abbrev tipMatrix : Matrix (Rows p q) (portLayout p q).port ℂ := (tip p q).mat

lemma tip_mat :
    tipMatrix p q = fromRows (condRows p * L p q) (q.gen.mat * R p q) :=
  Gen.duet_mat ..

/-! On the boundary, the family (up to unimodular row operations) is
also obtainable by column operations from the tip. -/

def spin (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    Matrix (portLayout p q).port (portLayout p q).port ℂ :=
  1 + z⁻¹ • (PortLayout.tagIn (legs p q) true * E * L p q)

lemma spin_left (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    L p q * spin p q E z = L p q := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, L]
  right
  rw [PortLayout.tagOut_tagIn_zero _ (by decide), Matrix.zero_mul, Matrix.zero_mul]

lemma spin_right (E : Matrix q.portLayout.port p.portLayout.port ℂ) (z : ℂ) :
    R p q * spin p q E z = R p q + z⁻¹ • (E * L p q) := by
  simp [spin, Matrix.mul_add, ← Matrix.mul_assoc, R]
  rw [PortLayout.tagOut_tagIn, Matrix.one_mul]

lemma cost_spin {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) {z : ℂ} (hz : ‖z‖ = 1) :
    Cost t (portLayout p q) (portLayout p q) (spin p q E z)
      (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) := by
  have h := (Cost.one t (portLayout p q)).add
    ((((Cost.tagIn t (legs p q) true).mul hc).mul (Cost.tagOut t (legs p q) false)).smul
      (show ‖z⁻¹‖ ≤ 1 by simp [hz])) ht
  rw [zero_add, add_zero, max_eq_right hc.nonneg, max_self] at h
  exact h.mono ht (by gcongr; exact rad_le p q)

variable [DecidableEq X]

def phase (z : ℂ) : Matrix (q.K ⊕ X) (q.K ⊕ X) ℂ :=
  fromBlocks 1 0 0 (z • (1 : Matrix X X ℂ))

def turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    Matrix (Rows p q) (Rows p q) ℂ :=
  fromBlocks 1 0 (z⁻¹ • C) (phase q z⁻¹)

variable [Fintype X]

lemma det_turn (C : Matrix (q.K ⊕ X) p.K ℂ) (z : ℂ) :
    (turn p q C z).det = z⁻¹ ^ Fintype.card X := by
  simp [turn, phase]

private lemma phase_mul {z : ℂ} (hz : z ≠ 0) :
    phase q z⁻¹ *
        fromRows (condRows q * R p q) (out p * L p q + z • (out q * R p q)) =
      q.gen.mat * R p q + z⁻¹ • (carry p q * L p q) := by
  rw [phase, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul,
    smul_mul, Matrix.one_mul, add_zero, zero_add, smul_add, inv_smul_smul₀ hz, carry,
    blocks q, fromRows_mul, fromRows_mul, Matrix.zero_mul]
  ext (_|_) <;> simp [add_comm]

lemma spin_eq {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    {C : Matrix (q.K ⊕ X) p.K ℂ} (hc : q.gen.mat * E = carry p q + C * condRows p)
    {z : ℂ} (hz : z ≠ 0) :
    tipMatrix p q * spin p q E z = turn p q C z * matrix p q z := by
  rw [tip_mat, fromRows_mul, Matrix.mul_assoc, spin_left, Matrix.mul_assoc, spin_right,
    Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc _ E, hc, Matrix.add_mul, smul_add,
    turn, matrix, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero,
    phase_mul p q hz, smul_mul, Matrix.mul_assoc]
  congr 1
  abel

lemma boundary {E : Matrix q.portLayout.port p.portLayout.port ℂ} {t a : ℝ} (ht : 0 < t)
    (hc : Cost t p.portLayout q.portLayout E a) (h : p.Action q 1 E)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ turn : Matrix (Rows p q) (Rows p q) ℂ,
      Surj turn ∧ ‖turn.det‖ = 1 ∧
      ∃ spin, Cost t (portLayout p q) (portLayout p q) spin
        (a + (2 * (p.portLayout.rad + q.portLayout.rad) + t)) ∧
        tipMatrix p q * spin = turn * matrix p q z := by
  obtain ⟨C,hC⟩ := correction p q h
  have hz' : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  refine ⟨turn p q C z, ?_, by simp [det_turn,hz], spin p q E z,
    cost_spin p q ht hc hz, spin_eq p q hC hz'⟩
  rw [Surj, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, det_turn]
  exact (isUnit_iff_ne_zero.mpr hz').inv.pow _

end Sail

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TaggedSum
section

/-!
# Tagging tight resources

The sharp sum bound for TP with lengths interpolating dimension
weights and uniform overhead.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace TensorBound

open Real (log)

lemma tp_extend [Fintype X] [Finite Y]
    {L : Layout Plane X} {K : Layout Plane Y} {t : X → ℂ}
    (h : TP L t a) {f : X → Y} (hf : Injective f) (r : L.Local K f) :
    TP K (Function.extend f t 0) a := by
  refine (h.res (Layout.res_kernel t
    (Layout.pure_eq (r.comp (L.local_fst K)) (L.local_snd K)))).congr (fun y => ?_)
  by_cases e : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := e
    simp [hf.eq_iff,hf.extend_apply]
  · simp [show ∀ x, f x ≠ y from fun x h => e ⟨x,h⟩]

variable [Fintype I]

private lemma combine {l m : I → ℝ}
    (hl : ∑ i, (2:ℝ)^(-l i) ≤ 1) (hm : ∑ i, (2:ℝ)^(-m i) ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i, (2:ℝ)^(-(a*l i + b*m i)) ≤ 1 := calc
  _ ≤ ∑ i, (a * (2:ℝ)^(-l i) + b * (2:ℝ)^(-m i)) := Finset.sum_le_sum fun i _ => by
    simp only [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    rw [show log 2 * -(a * l i + b * m i) =
      a * (log 2 * -l i) + b * (log 2 * -m i) by ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb s
  _ ≤ 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simpa only [mul_one,s] using add_le_add
      (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hm hb)

variable {X : I → Type} [∀ i, Fintype (X i)]

omit [∀ i, Fintype (X i)] in
private lemma occ_sum {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    ∑ i : {i // Nonempty (X i)}, f i ≤ ∑ i, f i := by
  rw [← Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => h _)

private lemma occ_bound [Nonempty I] [Nonempty (Sigma X)]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (s : a+b = 1) :
    ∑ i : {i // Nonempty (X i)},
      (2:ℝ) ^ (-(a * (bits (Sigma X) - bits (X i)) + b * bits I)) ≤ 1 := by
  apply combine _ _ ha hb s
  · have e (i : {i // Nonempty (X i)}) :
        (2:ℝ)^(-(bits (Sigma X) - bits (X i))) =
          Fintype.card (X i) / Fintype.card (Sigma X) := by
      have := i.2
      rw [neg_sub, Real.rpow_sub (by norm_num), rpow_bits, rpow_bits]
    simp only [e, ← Finset.sum_div]
    rw [div_le_one (by positivity), Fintype.card_sigma, Nat.cast_sum]
    exact occ_sum (f := fun i => Fintype.card (X i)) (fun _ => Nat.cast_nonneg _)
  · apply (occ_sum (f := fun _ => _) (fun _ => by positivity)).trans
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Real.rpow_neg (by norm_num), rpow_bits, mul_inv_cancel₀ (by positivity)]

/-- Sharp TP sum with a main term (cost d per row-bit)
and a smaller shared-tag overhead (extra width r). -/
lemma tp_digitPhase [Nonempty I] [Nonempty (Sigma X)] [Finite Y]
    {L : Layout Plane Y} {d r : ℝ}
    (hd : 0 < d) (hr : 0 ≤ r) (w : Width L.supp (d+r))
    {t : {i // Nonempty (X i)} → Y → ℂ}
    (h : ∀ i, TP L (t i) (d * bits (X i) + a)) :
    TP L (fun y => ∑ i, t i y)
      (d * bits (Sigma X) + a + r * bits I) := by
  have prop : d / (d+r) + r / (d+r) = 1 := by
    rw [← add_div, div_self (by positivity)]
  refine tp_sum_length w _ (occ_bound (by positivity) (by positivity) prop) (fun i => ?_)
  apply (h i).mono
  apply le_of_eq
  field_simp
  ring

end TensorBound

namespace Gen.Thread

variable [Fintype I] [Nonempty I] {X : I → Type} (g : ∀ i, Gen (X i))

def pin (i : I) (z : X i × (g i).portLayout.port) : Sigma X × (sigma g).portLayout.port :=
  (⟨i,z.1⟩,PortLayout.tag (fun j => (g j).portLayout) i z.2)

lemma pin_inj (i : I) : Injective (pin g i) := fun _ _ h => Prod.ext
  (sigma_mk_injective (congrArg Prod.fst h))
  (PortLayout.tag_injective _ i (congrArg Prod.snd h))

lemma pin_local (p : Plane) (i : I) :
    ((g i).portLayout.scene p (X i)).Local ((sigma g).portLayout.scene p (Sigma X)) (pin g i) := by
  have l : (g i).portLayout.net.Local (sigma g).portLayout.net
      (PortLayout.tag (fun j => (g j).portLayout) i) :=
    fun y x z => (PortLayout.tag_rel (fun j => (g j).portLayout) i x z y).mpr
  exact fun _ _ _ r => ⟨fun e => congrArg (Sigma.mk i) (r.1 e),(l.map wall) _ r.2⟩

lemma sigma_vec (w : Sigma X × (sigma g).portLayout.port) :
    ∑ i : {i // Nonempty (X i)}, Function.extend (pin g i) (vec (g i).mat) 0 w =
      vec (sigma g).mat w := by
  obtain ⟨⟨i,x⟩,p⟩ := w
  rw [Fintype.sum_eq_single ⟨i,⟨x⟩⟩]

  · change Function.extend (pin g i) (vec (g i).mat) 0 (⟨i,x⟩,p) = (sigma g).mat ⟨i,x⟩ p
    by_cases e : p ∈ Set.range (PortLayout.tag (fun j => (g j).portLayout) i)
    · obtain ⟨q,rfl⟩ := e
      rw [sigma_mat_tag]
      exact (pin_inj g i).extend_apply _ _ (x,q)
    · rw [sigma_mat_eq_zero g i x p e]
      refine Function.extend_apply' (f := pin g i) _ 0 _ ?_
      rintro ⟨z,h⟩; exact e ⟨z.2,congrArg Prod.snd h⟩
  · intro j hj
    refine Function.extend_apply' (f := pin g j) _ 0 _ ?_
    rintro ⟨z,h⟩; exact hj (Subtype.ext (congrArg Sigma.fst (congrArg Prod.fst h)))

lemma sigma_of_width [∀ i, Fintype (X i)] (t : ∀ i, (g i).Thread a)
    {r : ℝ} (hr : 0 ≤ r)
    (w : ∀ (s : Side) {h : ℝ}, 0 < h →
      Width ((sigma g).portLayout.scene (s.hub h) (Sigma X)).supp
        (far (sigma g).portLayout h + r)) :
    (sigma g).Thread (a + r * Real.log (Fintype.card I)) := by
  have nn : 0 ≤ (a + r * Real.log (Fintype.card I)) := add_nonneg (t Classical.ofNonempty).nonneg (mul_nonneg hr

    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))))

  rcases isEmpty_or_nonempty (Sigma X) with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn, OrthonormalRows.sigma g (fun i => (t i).fresh), fun s h hh => ?_⟩
  rw [add_div, mul_div_assoc, ← add_assoc, ← Real.logb, ← bits_eq,
    ← funext (sigma_vec g)]
  refine tp_digitPhase (hh.trans_le (le_far ..)) hr (w s hh) (fun i => ?_)
  refine tp_extend ?_ (pin_inj g i) (pin_local g _ i)
  exact ((t i).tp s hh).mono (add_le_add_left
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_piece (fun j => (g j).portLayout) i) h)
      (bits_nonneg _)) _)

end Gen.Thread
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowAlignment
section

/-!
# Aligning selected rows
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}
namespace TensorBound

variable [Fintype X] [Fintype Y] [Fintype Z]

open scoped InnerProductSpace

lemma OrthonormalRows.extend {M : Matrix X Y ℂ} (h : OrthonormalRows M)
    (d : Fintype.card (X ⊕ Z) = Fintype.card Y) :
    ∃ U : Matrix (X ⊕ Z) Y ℂ, OrthonormalRows U ∧ ∀ x, U (.inl x) = M x := by
  let v : X ⊕ Z → EuclideanSpace ℂ Y := Sum.elim (fun x => WithLp.toLp 2 (M x)) 0
  let s := Set.range (Sum.inl : X → X ⊕ Z)
  have o : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    rw [PiLp.inner_apply]
    change (M * Mᴴ) y x = _
    simp [h.eq, Matrix.one_apply, eq_comm, Subtype.ext_iff]
  obtain ⟨b,hb⟩ := o.exists_orthonormalBasis_extension_of_card_eq (by rw [d]; simp)
  refine ⟨Matrix.of (fun t => (b t).ofLp), ?_, fun x =>
    congrArg WithLp.ofLp (hb _ ⟨x,rfl⟩)⟩
  rw [fresh_iff]
  ext x y
  have f := orthonormal_iff_ite.mp b.orthonormal y x
  rw [PiLp.inner_apply] at f
  exact f.trans (by simp [Matrix.one_apply, eq_comm])

lemma bij_of_surj {M : Matrix X Y ℂ} (h : Surj M)
    (d : Fintype.card X = Fintype.card Y) : Bijective M.mulVec :=
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := M.mulVecLin)
    (by simp [d])).mpr h,h⟩

lemma ContainsRows.align
    [Fintype A] {M : Matrix Y A ℂ} {F : Matrix X A ℂ}
    (e : ContainsRows M F) (h : OrthonormalRows M) (k : OrthonormalRows F) :
    ∃ (Z : Type) (_ : Fintype Z) (U : Matrix (X ⊕ Z) Y ℂ),
      OrthonormalRows U ∧ Fintype.card (X ⊕ Z) = Fintype.card Y ∧
      ContainsRows (U*M) M ∧ (U*M).submatrix Sum.inl id = F := by
  have r : OrthonormalRows (F*Mᴴ) := by
    rw [fresh_iff, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc,e.factor h,k.eq]
  let Z := Fin (Fintype.card Y - Fintype.card X)
  have d : Fintype.card (X ⊕ Z) = Fintype.card Y := by
    rw [Fintype.card_sum,Fintype.card_fin]
    exact Nat.add_sub_of_le r.surj.dim_bound
  obtain ⟨U,hu,q⟩ := r.extend d
  refine ⟨Z,inferInstance,U,hu,d,fun v hv => ?_,?_⟩
  · apply (bij_of_surj hu.surj d).injective
    rw [mulVec_mulVec,hv,mulVec_zero]
  · refine Eq.trans ?_ (e.factor h)
    ext x y
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, q]
    rfl

open Spectrum

variable [DecidableEq X] {F : Matrix X Y ℂ}

lemma stave_bij (s : LogSVD F) : Bijective (s.left * keys s.pitch).mulVec := by
  refine bij_of_surj (fun v => ?_) rfl
  obtain ⟨u,hu⟩ := s.surjective v
  exact ⟨s.right *ᵥ u, by rw [mulVec_mulVec, ← s.eq_mul, hu]⟩

omit [Fintype Z] in
lemma ContainsRows.stave {M : Matrix Z Y ℂ} (e : ContainsRows M F) (s : LogSVD F) :
    ContainsRows M s.right := by
  intro v h
  apply (stave_bij s).injective
  rw [mulVec_mulVec, ← s.eq_mul, e v h,mulVec_zero]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.SmallSpan
section

/-!
# Semantics of small generators
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace Gen

/-- Fits in the span of a tight resource. -/
def Shade (g : Gen X) (a d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Matrix Y g.portLayout.port ℂ) (h : Surj M),
    (Gen.mk g.portLayout M h).Thread a ∧ Fintype.card Y ≤ d ∧ ContainsRows M g.mat

lemma Thread.shade [Fintype X] {g : Gen X} (t : g.Thread a) : g.Shade a (Fintype.card X) :=
  ⟨X,inferInstance,g.mat,g.surj,t,le_rfl,ContainsRows.refl _⟩

lemma Thread.spun_sigma [Fintype I] [Nonempty I] {X : I → Type}
    [∀ i, Fintype (X i)] (g : ∀ i, Gen (X i)) (t : ∀ i, (g i).Thread a)
    (r : ℝ) (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (Gen.sigma g).Thread (a + 4*r * Real.log (Fintype.card I)) := by
  have k : (Gen.sigma g).portLayout.rad ≤ r := PortLayout.rad_sigma_le _ hr
  have n := (Gen.sigma g).portLayout.rad_nonneg.trans k
  refine Thread.sigma_of_width g t (by positivity) (fun s h hh =>
    ((Gen.sigma g).portLayout.sceneWidth s h _).mono ?_)
  rw [abs_of_pos hh]
  exact add_le_add (le_far ..) (by linarith)

lemma Small.shade {g : Gen X} {d : ℝ} (h : g.Small a d) : g.Shade a d := by
  induction h with
  | mono _ e f ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t.mono e,c.trans f,q⟩
  | wire y X =>
    rw [wire_pulse]; exact (thread_pulse _).shade
  | pulse => exact (thread_pulse _).shade
  | @void X _ g =>
    let : Fintype X := Fintype.ofIsEmpty
    simpa using (thread_empty g).shade
  | push _ A _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.mul A⟩
  | rows _ f _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.rows f⟩
  | prod h k i j =>
    obtain ⟨X,_,M,hm,t,c,q⟩ := i
    obtain ⟨Y,_,N,hn,u,d,p⟩ := j
    refine ⟨X × Y,inferInstance,M ⊗ₖ N,hm.kron hn,t.prod u,?_,q.kron p t.fresh u.fresh⟩
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul c d (by positivity) h.size_nonneg
  | @sigma I _ _ X g _ _ _ r hr ih =>
    choose Y f M hm t c q using ih
    let k := fun i => Gen.mk (g i).portLayout (M i) (hm i)
    refine ⟨Sigma Y,inferInstance,(Gen.sigma k).mat,(Gen.sigma k).surj,
      Thread.spun_sigma k t r hr,?_,
      ContainsRows.stack M hm (fun i => (g i).mat) (fun i => (g i).surj) q⟩
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => c i

open Spectrum

/-- Selected orthonormal rows on a tight resource. -/
lemma Shade.expand [Fintype X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (k : OrthonormalRows g.mat) :
    ∃ (Z : Type) (_ : Fintype Z) (l : Gen (X ⊕ Z)),
      l.Thread a ∧ Fintype.card (X ⊕ Z) ≤ d ∧ front l = g := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  obtain ⟨Z,_,U,hu,e,_,r⟩ := q.align t.fresh k
  exact ⟨Z,inferInstance,_,t.push hu e, by rwa [e],
    (Gen.mk.injEq ..).mpr ⟨rfl,heq_of_eq r⟩⟩

lemma Shade.stave [Fintype X] [DecidableEq X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (s : LogSVD g.mat) :
    (Gen.mk g.portLayout s.right (fresh_iff.mpr s.right_mul).surj).Shade a d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  exact ⟨Y,inferInstance,M,hm,t,c,q.stave s⟩

/-- Align the K row-span and expand X, getting a tight resource. -/
lemma Shade.lift {K : Type} [Fintype K] {g : Gen (K ⊕ X)} {d : ℝ}
    (h : g.Shade a d) :
    ∃ c : Lift g, c.big.Thread a ∧ Fintype.card (K ⊕ c.Z) ≤ d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  let s := LogSVD.choose _ (front g).surj
  have k : ContainsRows M (front g).mat := q.rows Sum.inl
  obtain ⟨Z,_,U,hu,e,u,r⟩ := (k.stave s).align t.fresh (fresh_iff.mpr s.right_mul)
  let f : Lift g := {
    Z := Z
    full := U*M
    surj := hu.surj.mul hm
    sub := fun v hv => q v (u v hv)
    rot := s.left * keys s.pitch
    bij := stave_bij s
    top := fun v => by
      change _ *ᵥ ((U*M).submatrix Sum.inl id *ᵥ v) = (front g).mat *ᵥ v
      rw [r,mulVec_mulVec,← s.eq_mul] }
  exact ⟨f,t.push hu e,(show (Fintype.card (K ⊕ Z):ℝ) ≤ d by rwa [e])⟩

end Gen
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLaws
section

end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TotalVolume
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Matrix Classical

variable {X Y : Type} [Fintype X] [Fintype Y]

private lemma log_two : Real.log 2 ≤ 1 :=
  (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)

namespace Gen

lemma total_duet_bounds (g : Gen X) (h : Gen Y) (b : VolumeData)
    {r : ℝ} (hg : g.portLayout.rad ≤ r) (hh : h.portLayout.rad ≤ r) :
    (g.duet h).total b ∈ Set.Icc (g.total b + h.total b)
      (g.total b + h.total b + Fintype.card (X ⊕ Y) * r * Real.log 2) := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h₁ := total_sigma_ge (g.duetPart h) b
  have h₂ := total_sigma_le (g.duetPart h) b (r := r) (by rintro (_|_); exact hg; exact hh)
  simp only [Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h₁ h₂
  rw [duet, total_reindex, add_comm (g.total b), Fintype.card_sum, add_comm (Fintype.card X), Nat.cast_add]

  exact ⟨h₁,h₂⟩

lemma total_le_cost (b : VolumeData) {g g' : Gen X} {M} {a : ℝ}
    (hc : Cost b.t g.portLayout g'.portLayout M a)
    (eq : g.mat = g'.mat * M) :
    g.total b ≤ g'.total b + Fintype.card X * (2 * a) := by
  refine (total_le b eq hc.tpBank hc.op).trans ?_
  gcongr
  rw [mul_div_cancel₀ _ b.tpos.ne', two_mul]
  gcongr
  exact mul_le_of_le_one_right hc.nonneg log_two

end Gen

namespace PP

omit [Fintype Y] in
lemma push_cond (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  unfold cond push Gen.rows Gen.push
  dsimp
  congr 1
  ext x c
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

variable (b : VolumeData)

private lemma proof_pp (g : Gen X) : g.pp.total b = g.total b := by
  have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
  rw [total, Gen.total_empty (g.pp.cond), sub_zero]
  exact g.total_reindex b (Equiv.emptySum Empty X)

private lemma proof_empty [IsEmpty X] (p : PP X) : p.total b = 0 :=
  sub_eq_zero.mpr (p.gen.total_reindex b (Equiv.sumEmpty _ X).symm).symm

private lemma proof_wire (y : ℝ) [Nonempty X] : (PP.wire y X).total b = 0 := by
  rw [wire, proof_pp, Gen.total_wire]

private lemma proof_reindex (p : PP X) (e : X ≃ Y) :
    (p.reindex e).total b = p.total b :=
  congrArg (· - p.cond.total b)
    (p.gen.total_reindex b ((Equiv.refl _).sumCongr e.symm))

private lemma proof_gl [DecidableEq X] (p : PP X)
    (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).total b = p.total b + b.t * Real.log ‖M.det‖ := by
  simp only [total, push_cond]
  simp [push, Gen.total_push]
  abel

private lemma proof_shift [DecidableEq X] (p : PP X) (s : ℝ) :
    (p.shift b.t s).total b = p.total b + s * Fintype.card X := by
  rw [shift, proof_gl b, dilation, det_smul, det_one, mul_one, norm_pow, Real.log_pow,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp,
    mul_comm _ (s / b.t), ← mul_assoc, mul_div_cancel₀ _ b.tpos.ne']

private lemma flag_gen [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).gen = p.fiber.cond := by
  unfold push Gen.push cond fiber Gen.rows
  dsimp
  congr 1
  ext (k|x) c <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

private lemma proof_fiber [DecidableEq X] (p : PP (X ⊕ Y)) :
    (p.push _ (Surj.fst X Y)).total b + p.fiber.total b = p.total b := by
  have e : p.fiber.gen.total b = p.gen.total b := p.gen.total_reindex b (Equiv.sumAssoc ..)
  rw [total, total, total, push_cond, flag_gen, e]
  abel

private lemma proof_sigma {I : Type} [Fintype I] [Nonempty I]
    {A : I → Type} [∀ i, Fintype (A i)] (p : ∀ i, PP (A i))
    {r : ℝ} (hr : ∀ i, (p i).portLayout.rad ≤ r) :
    |(sigma p).total b - ∑ i, (p i).total b| ≤
      (∑ i, (p i).size) * r * Real.log (Fintype.card I) := by
  have e : (sigma p).gen.total b = (Gen.sigma fun i => (p i).gen).total b :=
    Gen.total_reindex _ b (Equiv.sigmaSumDistrib _ _).symm
  simp only [total, e, Finset.sum_sub_distrib]
  rw [sub_sub_sub_comm, abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (sub_nonneg.mpr
      (Gen.total_sigma_ge (fun i => (p i).cond) b))).trans
        (sub_le_iff_le_add'.mpr (Gen.total_sigma_le _ b hr))
  · refine ((sub_le_self _ (sub_nonneg.mpr (Gen.total_sigma_ge _ b))).trans
      (sub_le_iff_le_add'.mpr (Gen.total_sigma_le (fun i => (p i).cond) b hr))).trans ?_
    have hr0 : 0 ≤ r := (PortLayout.rad_nonneg _).trans (hr Classical.ofNonempty)
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr (Fintype.card_pos (α := I)))
    gcongr
    rw [size_eq]
    simp

open Sail

/-- The disk estimate. -/
private lemma disk_est [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    (p.gen.duet q.cond).total b ≤ (p.cond.duet q.gen).total b +
      Fintype.card (Rows p q) * (2 * (a + (2 * (p.portLayout.rad + q.portLayout.rad) + b.t))) := by
  rw [← Gen.total_reindex _ _ (zeroReorder p q), ← family_zero]
  have hdiff := diff_matrix p q
  have hf := Gen.dsh_total b (Sail.portLayout p q) (s := Metric.closedBall 0 1) (surj_matrix p q)
    (fun i j => (hdiff i j).continuous.continuousOn) (fun i j => (hdiff i j).differentiableOn)
  refine hf.le_const_closedBall zero_lt_one ?_ 0 (by simp)
  intro z hz'
  have hz : ‖z‖ = 1 := by simpa using hz'
  obtain ⟨T,hT,hd,S,hs,eq⟩ := boundary p q b.tpos hc h hz
  have k : ((family p q z).push T hT).total b ≤ (tip p q).total b + _ :=
    Gen.total_le_cost b hs eq.symm
  rw [Gen.total_push, hd, Real.log_one, mul_zero, add_zero] at k
  exact k

private lemma overhead {m n r t a : ℝ} (hm : 0 ≤ m) (hmn : m ≤ n)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    m * r * Real.log 2 + m * (2 * (a + (2*r + t))) ≤ n * (100 * (r + t + a)) := by
  rw [mul_assoc, ← mul_add]
  apply (mul_le_mul_of_nonneg_left _ hm).trans
    (mul_le_mul_of_nonneg_right hmn (by positivity))
  linarith [mul_le_of_le_one_right hr log_two]

private lemma proof_mono [DecidableEq X] {p q : PP X} {E} {a}
    (hc : Cost b.t p.portLayout q.portLayout E a) (h : p.Action q 1 E) :
    p.total b ≤ q.total b + (p.size + q.size) *
      (100 * (p.portLayout.rad + q.portLayout.rad + b.t + a)) := by
  have hp := le_add_of_nonneg_right (a := p.portLayout.rad) q.portLayout.rad_nonneg
  have hq := le_add_of_nonneg_left (a := q.portLayout.rad) p.portLayout.rad_nonneg
  rw [total, total, sub_add_eq_add_sub, le_sub_iff_add_le, sub_add_eq_add_sub,
    sub_le_iff_le_add', ← add_assoc]
  calc
    _ ≤ _ := (Gen.total_duet_bounds p.gen q.cond b hp hq).1
    _ ≤ _ := disk_est b hc h
    _ ≤ _ := add_le_add (Gen.total_duet_bounds p.cond q.gen b hp hq).2 le_rfl
    _ ≤ _ := by
      rw [add_assoc]
      apply add_le_add le_rfl
      refine overhead (Nat.cast_nonneg _) ?_
        (p.portLayout.rad_nonneg.trans hp) b.tpos.le hc.nonneg
      simp [size]

end PP

theorem Totals.of_estimates : Totals where
  pp b := PP.proof_pp b
  empty b := PP.proof_empty b
  wire b y _ := PP.proof_wire b y
  reindex b := PP.proof_reindex b
  gl b := PP.proof_gl b
  shift b := PP.proof_shift b
  fiber b := PP.proof_fiber b
  sigma b := PP.proof_sigma b
  mono b := PP.proof_mono b

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Defect
section

/-!
# Algebra of interchange
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

variable (p : PP X) (q : PP Y)

lemma defect_formula :
    defect b p q =
      Fintype.card q.K * p.gen.total b + Fintype.card p.K * q.gen.total b -
      (p.prod q).cond.total b +
      Fintype.card Y * p.cond.total b + Fintype.card X * q.cond.total b := by
  have e : (p.prod q).gen.total b = (p.gen.prod q.gen).total b :=
    Gen.total_reindex _ _ (PP.zip ..)
  rw [defect,net,e,Gen.total_prod,net,net]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

lemma photo_gen_total :
    (photo p.gen q.gen).gen.total b = (p.prod q).cond.total b := by
  rw [gen_photo,Gen.total_reindex]

lemma defect_views :
    defect b p q = (negative p.gen q.gen).total b - (photo p.gen q.gen).total b := by
  have e : (negative p.gen q.gen).gen.total b = (p.cond.prod q.gen).total b :=
    Gen.total_reindex _ _ (Equiv.prodSumDistrib ..).symm
  rw [defect_formula,PP.total,PP.total,e,photo_gen_total,cond_photo,cond_negative,
    show front p.gen = p.cond from rfl, show front q.gen = q.cond from rfl,
    Gen.total_prod,Gen.total_prod,Gen.total_prod]
  simp only [Fintype.card_sum,Nat.cast_add]
  ring

/-- When there is nothing to condition in p both views have no output. -/
lemma defect_zero [Totals] [IsEmpty p.K] : defect b p q = 0 := by
  rw [defect_views,Totals.empty,Totals.empty,sub_self]

lemma cond_swap : (p.prod q).cond.total b = (q.prod p).cond.total b := by
  let f : ((p.K ⊕ X) × q.K ⊕ p.K × Y) ≃ (q.prod p).K :=
    Equiv.sumCongr (Equiv.prodComm ..) (Equiv.prodComm ..)
  rw [← photo_gen_total, ← Gen.total_reindex (q.prod p).cond b f]
  symm
  apply Gen.Injection.total
  refine ⟨Equiv.prodComm ..,fun _ _ _ r => ⟨r.2,r.1⟩,(Equiv.prodComm ..).injective,?_,
    fun _ i h => (h ((Equiv.prodComm ..).surjective i)).elim⟩
  rintro (⟨_,_⟩|⟨_,_⟩) i <;> exact mul_comm ..

lemma defect_symm : defect b p q = defect b q p := by
  rw [defect_formula,defect_formula,cond_swap]
  ring

/-- The conjugate output resource. -/
abbrev foil := Cross.trail p.gen.shadow

lemma foil_prod : foil (p.prod q) = (foil p).prod (foil q) := by
  change Cross.trail (((p.gen.prod q.gen).shadow).rows _ (PP.zip ..).injective) = _
  rw [Gen.shadow_prod]
  rfl

lemma foil_near {a M : ℝ} (t : p.gen.Thread a) (hM : a + p.portLayout.rad + b.t ≤ M) :
    |net b p + (foil p).total b.flip| ≤ p.size * (8 * M) := by
  calc
    _ = |p.gen.total b - (p.cond.total b - (foil p).total b.flip)| := by unfold net; ring_nf
    _ ≤ _ := by
      apply (abs_sub ..).trans
      apply (add_le_add (t.total_near b) (t.complements b)).trans
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ p.size_nonneg
      linarith

lemma tight_estimate {s t M : ℝ} (tp : p.gen.Thread s) (tq : q.gen.Thread t)
    (hh : b.t + p.portLayout.rad + q.portLayout.rad + s + t ≤ M) :
    defect b p q ≤ 24 * M * (p.size * q.size) := by
  have hp := tp.nonneg
  have hq := tq.nonneg
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have hM : 0 ≤ M := by linarith [b.tpos]
  have tu : (p.prod q).gen.Thread (s+t) := (tp.prod tq).row_equiv (PP.zip ..)
  have r : (p.prod q).portLayout.rad ≤ p.portLayout.rad + q.portLayout.rad :=
    (PortLayout.rad_prod_le ..).trans (max_le (by linarith) (by linarith))

  have A := (abs_le.mp (foil_near b _ tp (M := M) (by linarith))).1
  have B := (abs_le.mp (foil_near b _ tq (M := M) (by linarith))).1
  have C := (abs_le.mp (foil_near b _ tu (M := M) (by linarith))).2
  rw [foil_prod,Gen.total_prod,PP.size_prod] at C
  rw [defect]
  linarith only [C, mul_le_mul_of_nonneg_left A (Nat.cast_nonneg (Fintype.card Y)),
    mul_le_mul_of_nonneg_left B (Nat.cast_nonneg (Fintype.card X)),
    mul_le_mul_of_nonneg_right q.dim_le_size (mul_nonneg p.size_nonneg hM),
    mul_le_mul_of_nonneg_right p.dim_le_size (mul_nonneg q.size_nonneg hM)]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Interchange
section

/-!
# Interchange beyond tight bases
-/

noncomputable section

open Function Filter OAI.NumberTheory.Transcendence.Tensor
open Matrix hiding vec
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (b : VolumeData)

/-- Fit both size and support bounds. -/
def Fits (b : VolumeData) (d u : ℝ) (p : PP X) : Prop :=
  p.size ≤ d ∧ b.t + p.portLayout.rad ≤ u

lemma Fits.push {d u : ℝ} {p : PP X} (h : Fits b d u p)
    (M : Matrix Y X ℂ) (e : Surj M) : Fits b d u (p.push M e) :=
  ⟨(p.size_push_le ..).trans h.1,h.2⟩

lemma Fits.mono [Totals] {d u : ℝ} {p q : PP X}
    (hp : Fits b d u p) (hq : Fits b d u q)
    {E : Matrix q.portLayout.port p.portLayout.port ℂ}
    (c : Cost b.t p.portLayout q.portLayout E 0) [DecidableEq X]
    (h : p.Action q 1 E) :
    p.total b ≤ q.total b + 400 * u * d := by
  apply (Totals.mono b c h).trans
  rw [show 400 * u * d = (d+d) * (100 * (u+u)) by ring]
  have := p.portLayout.rad_nonneg
  have := q.portLayout.rad_nonneg
  have := b.tpos
  exact add_le_add le_rfl (mul_le_mul (add_le_add hp.1 hq.1) (by linarith [hp.2,hq.2])
    (by positivity) (add_nonneg (p.size_nonneg.trans hp.1) (q.size_nonneg.trans hq.1)))

lemma views_fit {u d e : ℝ} (p : PP X) (q : PP Y)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :

    Fits b (d*e) u (photo p.gen q.gen) ∧ Fits b (d*e) u (negative p.gen q.gen) := by
  have r : b.t + (p.portLayout.prod q.portLayout).rad ≤ u := by
    have := PortLayout.rad_prod_le p.portLayout q.portLayout
    rcases le_total p.portLayout.rad q.portLayout.rad with h|h
    · rw [max_eq_right h] at this
      linarith [p.portLayout.rad_nonneg]
    · rw [max_eq_left h] at this
      linarith [q.portLayout.rad_nonneg]
  have k := mul_le_mul hp hq q.size_nonneg (p.size_nonneg.trans hp)
  refine ⟨⟨le_trans ?_ k,r⟩,⟨le_trans ?_ k,r⟩⟩
  · simp [photo,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * Fintype.card Y by positivity]
  · simp [negative,PP.size_eq]
    nlinarith [show (0:ℝ) ≤ Fintype.card X * (Fintype.card q.K + (Fintype.card Y:ℝ)) by positivity]

variable [Totals]

lemma defect_lower (p : PP X) (q : PP Y) :
    -defect b p q ≤ 400 * (b.t + p.portLayout.rad + q.portLayout.rad) * (p.size * q.size) := by
  obtain ⟨hf,hn⟩ := views_fit b p q le_rfl le_rfl le_rfl
  rw [defect_views,neg_sub,sub_le_iff_le_add']
  refine Fits.mono b hf hn (Cost.one ..) ?_
  intro v x h
  simp only [one_mulVec]
  exact photo_implies_negative v x h

abbrev enlarged (p : PP X) (c : Lift p.gen) : PP c.Z where
  K := p.K
  gen := c.big

lemma defect_lift {u d e : ℝ} (p : PP X) (q : PP Y) (c : Lift p.gen)
    (hp : p.size ≤ d) (hq : q.size ≤ e) (hc : (enlarged p c).size ≤ d)
    (hu : b.t + p.portLayout.rad + q.portLayout.rad ≤ u) :
    defect b p q ≤ defect b (enlarged p c) q + 800 * u * (d*e) := by
  obtain ⟨hf,hn⟩ := views_fit b p q hp hq hu
  obtain ⟨hf',hn'⟩ := views_fit b (enlarged p c) q hc hq hu
  change Fits _ _ _ (photo c.big q.gen) at hf'
  change Fits _ _ _ (negative c.big q.gen) at hn'
  have pos := Fits.mono b (Fits.push b hf' _ c.surj_spin) hf (Cost.one ..) (by
    intro v x h
    simp only [one_mulVec]
    exact c.photo_implies v x h)
  have neg := Fits.mono b hn (Fits.push b hn' _ c.surj_spin) (Cost.one ..) (by
    intro v x h
    simp only [one_mulVec]
    exact c.implies_negative v x h)
  rw [Totals.gl] at pos neg
  rw [defect_views,defect_views]
  change _ ≤ (negative c.big q.gen).total b - (photo c.big q.gen).total b + _
  linarith only [pos,neg]

theorem bounds : Bounds 1624 where
  nonneg := by norm_num
  lower b _ _ _ _ p q := by
    apply (defect_lower b p q).trans
    have := b.tpos
    have := p.portLayout.rad_nonneg
    have := q.portLayout.rad_nonneg
    rw [mul_assoc _ p.size q.size]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg p.size_nonneg q.size_nonneg)
  upper b _ _ _ _ p q s t d e hp hq := by
    obtain ⟨i,ti,di⟩ := hp.shade.lift
    obtain ⟨j,tj,ej⟩ := hq.shade.lift
    let r := enlarged p i
    let l := enlarged q j
    let u := b.t + p.portLayout.rad + q.portLayout.rad + s + t
    have h : b.t + p.portLayout.rad + q.portLayout.rad ≤ u := by
      unfold u; linarith [hp.err_nonneg,hq.err_nonneg]
    have h' : b.t + q.portLayout.rad + r.portLayout.rad ≤ u := by
      rw [add_right_comm]; exact h
    have hu := (add_nonneg (add_nonneg b.tpos.le p.portLayout.rad_nonneg) q.portLayout.rad_nonneg).trans h
    have A := defect_lift b p q i hp.card hq.card di h
    have B := defect_lift b q r j hq.card di ej h'
    rw [defect_symm b q r, defect_symm b l r] at B
    have C := (tight_estimate b r l ti tj (M := u) le_rfl).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul di ej l.size_nonneg hp.size_nonneg)
        (by positivity))
    change _ ≤ 1624 * u * d * e
    linarith only [A,B,C]

end TensorBound

open TensorBound

theorem HasInterchange.of_estimates [Totals] : HasInterchange where
  bounds := ⟨_,TensorBound.bounds⟩
  exact_left b _ _ _ _ g q := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    exact defect_zero ..
  exact_right b _ _ _ _ p g := by
    have : IsEmpty g.pp.K := inferInstanceAs (IsEmpty Empty)
    rw [defect_symm]
    exact defect_zero ..

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
