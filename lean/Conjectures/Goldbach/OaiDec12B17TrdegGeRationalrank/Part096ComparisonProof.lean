import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part015ReflectionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part047LatticeOperations
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part076LaurentApproximations
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part089ExpressionPresentations

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.DistanceComparison
section

/-!
# Comparing distances on shifted lattices

Joint upper bounds on the call functions in both directions give an upper bound
on the distance. For families of lattice elements, we pass from pointwise eventual
bounds to a uniform bound on a compact interval. A uniform strip for the first pair
then suffices to compare the distances with arbitrarily small error.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open Filter Set

private lemma tail_bound {X Y : Type*} [Lattice X] [Book X] [Light X]
    [Lattice Y] [Book Y] [Light Y]
    {x y : X} {z w : Y} {M ε : ℝ} (hm : 0 < M) (hs : Strip x y M)
    (h : ∀ t ∈ Icc 0 M, call x y t ≤ call z w t + ε / (2*M)) :
    tail x y 0 ^ 2 ≤ tail z w 0 ^ 2 + ε := by
  let A t := tail x y t ^ 2 - tail z w t ^ 2
  let B t := call x y t - call z w t
  have der t : HasDerivAt A (-2 * B t) t := by
    unfold B
    rw [mul_sub,neg_mul,neg_mul]
    exact (tail_sq_hasDerivAt ..).sub (tail_sq_hasDerivAt ..)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope A (fun t => -2 * B t) hm
    (fun t _ => (der t).continuousAt.continuousWithinAt)
    (fun t _ => der t)
  rw [sub_zero, eq_div_iff hm.ne'] at e
  have hb : B t * (2*M) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp
      (sub_le_iff_le_add'.mpr (h _ (Ioo_subset_Icc_self ht)))
  have van : tail x y M = 0 := by
    simpa only [tail_shift_left, zero_add] using tail_zero_of_le hs.2
  have ha : A M ≤ 0 := by simpa [A,van] using sq_nonneg (tail z w M)
  suffices A 0 ≤ ε from sub_le_iff_le_add'.mp this
  linarith only [e,hb,ha]

variable {ι : Type*} {X Y : ι → Type*}
  [∀ i, Lattice (X i)] [∀ i, Book (X i)]
  [∀ i, Lattice (Y i)] [∀ i, Book (Y i)]

/-- Eventual comparison of the call functions, up to arbitrary positive error. -/
def EventuallyCallLE (l : Filter ι) (x y : ∀ i, X i) (z w : ∀ i, Y i) : Prop :=
  ∀ t ε : ℝ, 0 < ε → ∀ᶠ i in l, call (x i) (y i) t ≤ call (z i) (w i) t + ε

variable {l : Filter ι} {x y : ∀ i, X i} {z w : ∀ i, Y i}

private lemma call_error {S : Type*} [Lattice S] [Book S] (a b : S) {s t d : ℝ}
    (h : dist s t < d) : call a b s ≤ call a b t + d := by
  apply sub_le_iff_le_add'.mp
  apply (le_abs_self _).trans
  rw [← Real.dist_eq]
  exact ((lipschitz_call a b).dist_le_mul s t).trans (by simpa using h.le)

lemma EventuallyCallLE.eventually_uniform_le_on (h : EventuallyCallLE l x y z w) {K : Set ℝ} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ K, call (x i) (y i) t ≤ call (z i) (w i) t + ε := by
  have hp : 0 < ε/3 := by positivity
  obtain ⟨T,_,fin,cov⟩ := hk.finite_cover_balls hp
  filter_upwards [fin.eventually_all.mpr (fun t _ => h t _ hp)] with i hi t ht
  obtain ⟨s,hs,d⟩ := mem_iUnion₂.mp (cov ht)
  rw [Metric.mem_ball] at d
  linarith only [hi s hs, call_error (x i) (y i) d,
    call_error (z i) (w i) ((dist_comm s t).trans_lt d)]

private lemma tail_LE [∀ i, Light (X i)] [∀ i, Light (Y i)]
    (h : EventuallyCallLE l x y z w) {M : ℝ}
    (hs : ∀ᶠ i in l, Strip (x i) (y i) M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, tail (x i) (y i) 0 ^ 2 ≤ tail (z i) (w i) 0 ^ 2 + ε := by
  have hm : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  filter_upwards [hs, h.eventually_uniform_le_on (K := Icc 0 (max M 1)) isCompact_Icc
    (show 0 < ε / (2 * max M 1) by positivity)] with i hi ki
  exact tail_bound hm (hi.mono (le_max_left ..)) ki

variable [∀ i, MetricSpace (X i)] [∀ i, Priced (X i)]
  [∀ i, MetricSpace (Y i)] [∀ i, Priced (Y i)]

lemma EventuallyCallLE.eventually_dist_le_add (h : EventuallyCallLE l x y z w) (k : EventuallyCallLE l y x w z) {M : ℝ}
    (hs : ∀ᶠ i in l, Strip (x i) (y i) M)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, dist (x i) (y i) ≤ dist (z i) (w i) + ε := by
  have hp : 0 < ε^2/2 := by positivity
  filter_upwards [tail_LE h hs hp, tail_LE k (hs.mono fun _ hi => hi.symm) hp] with i hi ki
  apply le_of_sq_le_sq _ (add_nonneg dist_nonneg hε.le)
  rw [dist_sq_tail, add_sq, dist_sq_tail]
  linarith only [hi,ki,mul_nonneg (dist_nonneg (x := z i) (y := w i)) hε.le]

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.Comparison
section

/-!
# Metric comparison from lattice presentations

The comparison theorem represents the transformed expressions in a space
of nonpositive curvature and compares distances after permitted maps.
-/

section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice MetricComparison

def HasExpressionDistanceComparison : Prop :=
  ∀ [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan}
      {w : Waist j.plan} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s),
    ExpressionDistanceComparison d.permit w () s.θ

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PriceComparison
section

/-!
# Comparing call functions across places

The bounds on both orders of merging give upper bounds for call functions
under permitted transformations.
-/

noncomputable section

open OAI.Analysis

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

open ShiftedLattice

def Tilt (a : Bool) (x y : RealGerm cloud) (e : ℝ) : Prop :=
  y ≤ x + liftH e ∧ (a = false → x ≤ y + liftH e)

private lemma tilt_trim {a : Bool} {x y : ℕ → ℝ} {e : ℝ}
    (h : ∀ᶠ b in cloud, Favor a (x b) (y b) e) :
    Tilt a (trim cloud x) (trim cloud y) e := by
  rw [Tilt, liftH_ht, ← trim_const, ← trim_add, ← trim_add]
  exact ⟨trim_mono (h.mono fun _ hb => hb.1), fun ha => trim_mono (h.mono fun _ hb => hb.2 ha)⟩

lemma Tilt.favor {a : Bool} {x y e : ℝ}
    (h : Tilt a (liftH x) (liftH y) e) : Favor a x y e := by
  simpa only [Tilt, ← map_add, liftH_le, Favor] using h

private lemma strip_shift {Z H : Type*} [Lattice Z] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger Z H] {x y : Z} {r : ℝ} (h : Strip x y r) (t : ℝ) :
    Strip (shift x t) y (|t| + r) := by
  apply Strip.trans _ h
  refine ⟨shift_mono_right _ (le_abs_self _), ?_⟩
  rw [shift_shift]
  exact (shift_zero x).symm.trans_le
    (shift_mono_right _ (neg_le_iff_add_nonneg'.mp (neg_le_abs _)))

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

omit [HasFullValueGroup] in
lemma surjA (g : PairedOperator f X) (i b) : Surj (g.panelArch i b) :=
  Onto.of_inverse _ ((g.arch i).forward b)

omit [HasFullValueGroup] in
lemma surjP (g : PairedOperator f X) (i b) : Surj (g.panelLoc i b) :=
  Onto.of_inverse _ (g.loc i b).val_inv

section A

variable [Sound]
omit [HasFullValueGroup]

def moveA (g : PairedOperator f X) (x : ArchimedeanLattices j f X) : ArchimedeanLattices j f X :=
  fun i => (x i).push _ _ (surjA g i)

private lemma moveA_mul (g h : PairedOperator f X) (x : ArchimedeanLattices j f X) :
    moveA (g*h) x = moveA g (moveA h x) :=
  funext fun i => (Lat.push_push _ _ _ _ _ (surjA h i) (surjA g i)).symm

lemma relativeA (g h : PairedOperator f X) (x y : ArchimedeanLattices j f X) (i) (t : ℝ) :
    call (moveA g x i) (moveA h y i) t = call (x i) (moveA (g⁻¹*h) y i) t := by
  rw [← PhA.calls (x i) _ (surjA g i)]
  change _ = call _ (moveA g (moveA (g⁻¹*h) y) i) t
  rw [← moveA_mul, mul_inv_cancel_left]
  rfl

end A

section P

variable [ValuedLatticeLaws]

def moveP (g : PairedOperator f X) (x : LocalLattices d X) : LocalLattices d X :=
  fun i => (x i).push _ _ (surjP g i)

private lemma moveP_mul (g h : PairedOperator f X) (x : LocalLattices d X) :
    moveP (g*h) x = moveP g (moveP h x) :=
  funext fun i => (ValuedLattice.push_push _ _ _ _ _ (surjP h i) (surjP g i)).symm

lemma relativeP (g h : PairedOperator f X) (x y : LocalLattices d X) (i) (t : ℝ) :
    call (moveP g x i) (moveP h y i) t = call (x i) (moveP (g⁻¹*h) y i) t := by
  rw [← PhP.calls (x i) _ (surjP g i)]
  change _ = call _ (moveP g (moveP (g⁻¹*h) y) i) t
  rw [← moveP_mul, mul_inv_cancel_left]
  rfl

lemma moveP_same {g h : PairedOperator f X} (e : g.EventuallyEqLocal h) (x : LocalLattices d X) :
    ∀ᶠ i in f.V, moveP g x i = moveP h x i :=
  e.mono fun _ hi => ValuedLattice.push_congr _ (hi.mono fun _ hb => congrArg _ hb)

end P

lemma stripA [Sound] {x : ArchimedeanLattices j f X} {r : ℝ} (hx : ∀ i, Strip (x i) (origin ..) r)
    {g : PairedOperator f X} (hg : (d.scope a).ok g) :
    ∃ R, ∀ᶠ i in f.V, Strip (moveA g x i) (origin ..) R := by
  obtain ⟨c,h⟩ := hg.1.mild_arch
  obtain ⟨e,k⟩ := hg.2.mild_arch
  refine ⟨r + max c e,?_⟩
  filter_upwards [h.relax (le_max_left c e), k.relax (le_max_right c e)] with i hi ki
  exact PhA.strip (surjA g i) (g.arch i).forward hi ki (hx i)

lemma stripP [ValuedLatticeLaws] {x : LocalLattices d X} {r : ℝ} (hx : ∀ i, Strip (x i) (originₚ ..) r)
    {g : PairedOperator f X} (hg : (d.scope a).ok g) :
    ∃ R, ∀ᶠ i in f.V, Strip (moveP g x i) (originₚ ..) R := by
  obtain ⟨c,h⟩ := hg.1.mild_loc
  obtain ⟨e,k⟩ := hg.2.mild_loc
  refine ⟨r + max c e,?_⟩
  filter_upwards [h.relax (le_max_left c e), k.relax (le_max_right c e)] with i hi ki
  exact PhP.strip (surjP g i) (fun b => (g.loc i b).val_inv) hi ki (hx i)

variable [Sound] [ValuedLatticeLaws]
variable {x y : ArchimedeanLattices j f X} {z w' : LocalLattices d X} {r v : ℝ}
  {g h : PairedOperator f X} {ε : ℝ}

private lemma tilt_gap (hs : j.plan.Sized X)
    (hx : ∀ i, Strip (x i) (origin ..) r)
    (hz : ∀ i, Strip (z i) (originₚ ..) r)
    (hy : ∀ i, Strip (y i) (origin ..) v)
    (hw : ∀ i, Strip (w' i) (originₚ ..) v)
    (cx : Compat d x z) (cy : Compat d y w')
    (hg : d.Allowed a g) (hε : 0 < ε) :
    ∀ᶠ i in f.V,
      Tilt a (gap (moveA g x i) (y i)) (gap (moveP g z i) (w' i)) ε := by
  obtain ⟨M,m⟩ := hg
  obtain ⟨t,ft,tStep⟩ := cx
  obtain ⟨q,fq,qStep⟩ := cy
  have neg := score ft fq hs (legalZero d X) (half_pos hε)
  rw [(runZero d X).1, (runZero d X).2] at neg
  filter_upwards [tStep,qStep,m.arch.tiny (-v-r),m.loc.tiny (-v-r),
    score ft fq hs m.toLegal (half_pos hε), neg] with i ti qi ta tp pos neg
  obtain ⟨u₁,u₂,h₁,h₂,e₁,e₂⟩ := ti
  obtain ⟨v₁,v₂,k₁,k₂,s₁,s₂⟩ := qi
  rw [moveA,moveP,h₁,h₂,k₁,k₂,
    PhA.gap_price u₁ v₁ (surjA g i) (N := d.runArch M i) (h₁ ▸ hx i) (k₁ ▸ hy i) ta,
    PhP.gap_price u₂ v₂ (surjP g i) (N := d.runLoc M i) (h₂ ▸ hz i) (k₂ ▸ hw i) tp]
  apply tilt_trim
  filter_upwards [pos, neg] with b pb nb
  rw [e₁,e₂,s₁,s₂] at pb nb
  exact pb.sub nb

lemma tilt_call (hs : j.plan.Sized X)
    (hx : ∀ i, Strip (x i) (origin ..) r)
    (hz : ∀ i, Strip (z i) (originₚ ..) r)
    (hy : ∀ i, Strip (y i) (origin ..) v)
    (hw : ∀ i, Strip (w' i) (originₚ ..) v)
    (cx : Compat d x z) (cy : Compat d y w')
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (t : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V,
      Tilt a (call (moveA g x i) (moveA h y i) t)
        (call (moveP g z i) (moveP h w' i) t) ε := by
  filter_upwards [tilt_gap hs hy hw
    (fun i => strip_shift (hx i) t) (fun i => strip_shift (hz i) t)
    cy (cx.shift t) (hg.2.mul hh.1) hε] with i hi
  rw [relativeA, relativeP]
  exact hi

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ComparisonProof
section

/-!
# Construction of the metric comparison

Local lattice presentations determine points of the metric ultralimit.
Permitted maps preserve the bounded-strip hypotheses needed for distance
comparison.
-/

noncomputable section

open OAI.Analysis

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation ThermalPrice MetricComparison ShiftedLattice Circuit Pairing CAT Filter Topology

private theorem finish {ι : Type*} {l : Filter ι} {a : Bool} {x y : ι → ℝ} {c : ℝ}
    (h : ∀ ε, 0 < ε → ∀ᶠ i in l, Favor a (x i) (y i) ε)
    (k : Tendsto y l (𝓝 c)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, c ≤ x i + ε) ∧
      (a = false → Tendsto x l (𝓝 c)) := by
  constructor
  · intro ε hε
    filter_upwards [h _ (half_pos hε),
      k.eventually (le_mem_nhds (sub_lt_self c (half_pos hε)))] with i hi ki
    linarith only [hi.1,ki]
  · intro ha
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h _ (half_pos hε), Metric.tendsto_nhds.mp k _ (half_pos hε)] with i hi ki
    rw [Real.dist_eq,abs_lt] at ki ⊢
    constructor <;> linarith only [hi.1,hi.2 ha,ki.1,ki.2]

private theorem dist_eq_of_call_eq {X : Type*} [Lattice X] [Book X]
    [MetricSpace X] [Priced X] {x y z w : X}
    (h : ∀ t, call x y t = call z w t) (k : ∀ t, call y x t = call w z t) :
    dist x y = dist z w := by
  rw [← callDist_eq, ← callDist_eq]
  simp only [callDist, tail, funext h, funext k]

section

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}
variable [ValuedLatticeLaws]

-- Specialize Cloud's instance to ease lookup at our explicit environment.
private theorem origin_instance {ι : Type} (W : ValuedEnvironment ι) (R : Reg ι) :
    IsOrigin (originₚ W R) := inferInstance

local instance (d : PairedEvaluations u s) (i : f.I) (R : Reg ℕ) : IsOrigin (originₚ (localEnvironment d i) R) :=
  origin_instance ..

private theorem cat_instance {ι : Type} (W : ValuedEnvironment ι) (R : Reg ι) :
    CAT.Space (ValuedOriginComponent W R) := inferInstance

local instance (d : PairedEvaluations u s) (i : f.I) (R : Reg ℕ) : CAT.Space (ValuedOriginComponent (localEnvironment d i) R) :=
  cat_instance ..

variable [Sound] [HasCellAction]

private def ray (s : ArchimedeanPhases j f w) (g : PairedOperator f X) (x : Expr f w X) (i : f.I) :
    Presentation.Cell (f.env i ()) (X.post j.plan (f.n i)) :=
  run (g.arch i) (x.sample i () (s.θ i))

private abbrev o (d : PairedEvaluations u s) (X : Rack) (i : f.I) := valuedComponentOrigin (localEnvironment d i) (X (f.n i))

open Classical in
private def localRay (d : PairedEvaluations u s) (g : PairedOperator f X) (x : Expr f w X) (i : f.I) :
    ValuedOriginComponent (localEnvironment d i) (X (f.n i)) :=
  if h : Same (originₚ ..) (moveP g (localPresentation d x) i)
  then ⟨_,h⟩ else o d X i

variable {g h g' h' : PairedOperator f X}

omit [HasFullValueGroup] [ValuedLatticeLaws] in
private lemma ray_val (s : ArchimedeanPhases j f w) (x : Expr f w X) (i) :
    (ray s g x i).val = moveA g (archimedeanPresentation s x) i :=
  runVal ..

private lemma localRay_val (hg : (d.scope a).ok g) (x : Expr f w X) :
    ∀ᶠ i in f.V, (localRay d g x i).val = moveP g (localPresentation d x) i := by
  obtain ⟨_,h⟩ := stripP (localPresentation_strip d x) hg
  filter_upwards [h] with i hi
  rw [localRay, dite_eq_left (hi.symm.same (originₚ ..))]

private lemma bounded (hg : (d.scope a).ok g) (x : Expr f w X) :
    ∃ R, ∀ᶠ i in f.V, Strip (localRay d g x i) (o d X i) R := by
  obtain ⟨R,h⟩ := stripP (localPresentation_strip d x) hg
  refine ⟨R,?_⟩
  filter_upwards [h,localRay_val hg x] with i hi e
  rw [← e] at hi
  exact hi

private lemma favor_call (hs : j.plan.Sized X)
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (x y : Expr f w X)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, Favor a (call (ray s g x i) (ray s h y i) t)
      (call (localRay d g x i) (localRay d h y i) t) ε := by
  filter_upwards [localRay_val hg x, localRay_val hh y,
    tilt_call hs (archimedeanPresentation_strip s x) (localPresentation_strip d x) (archimedeanPresentation_strip s y) (localPresentation_strip d y)
      (presentations_compatible d x) (presentations_compatible d y) hg hh t hε] with i ex ey hi
  apply Tilt.favor
  rw [Cell.liftH_call (ray s g x i), Component.liftH_call, ray_val, ray_val, ex, ey]
  exact hi

private lemma favor_dist (hs : j.plan.Sized X)
    (hg : (d.scope a).ok g) (hh : (d.scope a).ok h) (x y : Expr f w X)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in f.V, Favor a (expressionDistance () s.θ g x h y i)
      (dist (localRay d g x i) (localRay d h y i)) ε := by
  change ∀ᶠ i in f.V, Favor a (dist (ray s g x i) (ray s h y i)) _ _
  unfold Favor
  rw [eventually_and]
  constructor
  · obtain ⟨_,u⟩ := bounded hg x
    obtain ⟨_,v⟩ := bounded hh y
    exact EventuallyCallLE.eventually_dist_le_add
      (fun t _ hp => (favor_call hs hg hh x y t hp).mono fun _ hi => hi.1)
      (fun t _ hp => (favor_call hs hh hg y x t hp).mono fun _ hi => hi.1)
      ((u.and v).mono fun _ i => i.1.trans i.2.symm) hε
  · rw [eventually_imp_distrib_left]
    intro ha
    obtain ⟨R,u⟩ := stripA (archimedeanPresentation_strip s x) hg
    obtain ⟨S,v⟩ := stripA (archimedeanPresentation_strip s y) hh
    refine EventuallyCallLE.eventually_dist_le_add
      (fun t _ hp => (favor_call hs hg hh x y t hp).mono fun _ hi => hi.2 ha)
      (fun t _ hp => (favor_call hs hh hg y x t hp).mono fun _ hi => hi.2 ha)
      (M := R+S) ?_ hε
    filter_upwards [u,v] with i ui vi
    rw [← ray_val] at ui vi
    exact ui.trans vi.symm

private lemma same_call (hg : (d.scope a).ok g) (hh : (d.scope a).ok h)
    (hg' : (d.scope a).ok g') (hh' : (d.scope a).ok h') (x y : Expr f w X)
    (e : (g⁻¹*h).EventuallyEqLocal (g'⁻¹*h')) :
    ∀ᶠ i in f.V, ∀ t,
      call (localRay d g x i) (localRay d h y i) t =
      call (localRay d g' x i) (localRay d h' y i) t := by
  filter_upwards [localRay_val hg x, localRay_val hh y,
    localRay_val hg' x, localRay_val hh' y,
    moveP_same e (localPresentation d y)] with i u v u' v' eq t
  apply (liftH_inj (H := OAI.Analysis.RealGerm cloud)).mp
  rw [Component.liftH_call, Component.liftH_call, u,v,u',v', relativeP, relativeP, eq]

private lemma same_dist (hg : (d.scope a).ok g) (hh : (d.scope a).ok h)
    (hg' : (d.scope a).ok g') (hh' : (d.scope a).ok h') (x y : Expr f w X)
    (e : (g⁻¹*h).EventuallyEqLocal (g'⁻¹*h')) :
    ∀ᶠ i in f.V,
      dist (localRay d g x i) (localRay d h y i) =
      dist (localRay d g' x i) (localRay d h' y i) := by
  have r : (g⁻¹*h)⁻¹.EventuallyEqLocal ((g'⁻¹*h')⁻¹) :=
    e.mono fun _ hi => hi.mono fun _ hb => congrArg Inv.inv hb
  simp only [mul_inv_rev, inv_inv] at r
  filter_upwards [same_call hg hh hg' hh' x y e, same_call hh hg hh' hg' y x r]
    with i hi ki
  exact dist_eq_of_call_eq hi ki

open Classical in
private def pt (d : PairedEvaluations u s) (g : PairedOperator f X) (x : Expr f w X) : UL f.V (o d X) :=
  if h : UL.Near f.V (localRay d g x) (o d X) then h.pt else UL.base ..

private lemma reaches (hg : (d.scope a).ok g) (x : Expr f w X) :
    UL.Lim (localRay d g x) (pt d g x) := by
  obtain ⟨R,h⟩ := bounded hg x
  have k : UL.Near f.V (localRay d g x) (o d X) :=
    ⟨R,h.mono fun _ hi => hi.dist_le⟩
  rw [pt,dite_eq_left k]
  exact k.lim_pt

private def mirror (d : PairedEvaluations u s) (hs : j.plan.Sized X) : ExpressionReflection d.permit w () s.θ X where
  Y := UL f.V (o d X)
  pt := pt d
  contract {_ _ x y} hg hh _ _ :=
    (finish (favor_dist hs hg hh x y) ((reaches hg x).dist (reaches hh y))).1
  detect {_ _ x y} hg hh _ _ :=
    (finish (favor_dist hs hg.1 hh.1 x y) ((reaches hg.1 x).dist (reaches hh.1 y))).2 rfl
  equivariant {_ _ _ _ x y} hg hh hg' hh' _ _ e :=
    tendsto_nhds_unique
      (((reaches hg x).dist (reaches hh y)).congr' (same_dist hg hh hg' hh' x y e))
      ((reaches hg' x).dist (reaches hh' y))

end

theorem HasExpressionDistanceComparison.of_valuedLatticeTheory :
    ValuedLatticeTheory → HasExpressionDistanceComparison := by
  intro service ν p hp u j f w s d sound wires X hs
  exact ⟨mirror d hs⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end
