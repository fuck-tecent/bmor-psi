import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.PointedLimit
section

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

namespace UL

/-- Eventual boundedness of distances. -/
def Near (U : Ultrafilter ι) (x y : ∀ i, X i) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ C

theorem Near.refl (x : ∀ i, X i) : Near U x x :=
  ⟨0, Eventually.of_forall fun _ => (dist_self _).le⟩

theorem Near.symm : Near U x y → Near U y x := fun ⟨C, h⟩ =>
  ⟨C, h.mono fun _ h => (dist_comm ..).le.trans h⟩

theorem Near.trans : Near U x y → Near U y z → Near U x z :=
  fun ⟨a, h⟩ ⟨b, h'⟩ => ⟨a + b, (h.and h').mono fun i hi =>
    (dist_triangle _ (y i) _).trans (add_le_add hi.1 hi.2)⟩

theorem Near.of_le_tendsto {f : ι → ℝ} {a : ℝ} (hf : Tendsto f U (𝓝 a))
    (h : ∀ᶠ i in (U : Filter ι), dist (x i) (y i) ≤ f i) : Near U x y :=
  ⟨a + 1, (h.and (hf.eventually_lt_const (lt_add_one a))).mono fun _ hi =>
    hi.1.trans hi.2.le⟩

theorem Near.of_tendsto {a : ℝ}
    (h : Tendsto (fun i => dist (x i) (y i)) U (𝓝 a)) : Near U x y :=
  .of_le_tendsto h <| Eventually.of_forall fun _ => le_rfl

theorem Near.tendsto (h : Near U x y) :
    Tendsto (fun i => dist (x i) (y i)) U (𝓝 (limUnder (U : Filter ι)
      (fun i => dist (x i) (y i)))) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => dist (x i) (y i)) (hC.mono fun _ hi => ⟨dist_nonneg, hi⟩)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

structure Pre (U : Ultrafilter ι) (o : ∀ i, X i) where
  val : ∀ i, X i
  bound : Near U val o

def preDist (x y : Pre U o) : ℝ :=
  limUnder (U : Filter ι) (fun i => dist (x.val i) (y.val i))

lemma tendsto_preDist (x y : Pre U o) :
    Tendsto (fun i => dist (x.val i) (y.val i)) (U : Filter ι) (𝓝 (preDist x y)) :=
  (x.bound.trans y.bound.symm).tendsto

instance : PseudoMetricSpace (Pre U o) where
  dist := preDist
  dist_self x :=
    tendsto_nhds_unique (tendsto_preDist x x) (by simp)
  dist_comm x y := by simp only [preDist, dist_comm]
  dist_triangle x y z := le_of_tendsto_of_tendsto (tendsto_preDist x z)
    ((tendsto_preDist x y).add (tendsto_preDist y z))
    (Eventually.of_forall fun i => dist_triangle (x.val i) (y.val i) (z.val i))

end UL

/-- The pointed ultralimit. -/
def UL (U : Ultrafilter ι) (o : ∀ i, X i) := SeparationQuotient (UL.Pre U o)

namespace UL

instance : MetricSpace (UL U o) := inferInstanceAs (MetricSpace (SeparationQuotient _))

def Near.pt (h : Near U x o) : UL U o := SeparationQuotient.mk (Pre.mk x h)

variable {a b : UL U o}

/-- Representation relation. -/
def Lim (x : ∀ i, X i) (a : UL U o) : Prop :=
  ∃ h : Near U x o, h.pt = a

theorem Near.lim_pt (h : Near U x o) : Lim x h.pt := ⟨h, rfl⟩

theorem Near.lim (h : Near U x o) : ∃ a : UL U o, Lim x a := ⟨_, h.lim_pt⟩

theorem Lim.bounded : Lim x a → Near U x o := fun ⟨h, _⟩ => h

theorem Lim.unique : Lim x a → Lim x b → a = b :=
  fun ⟨_, h⟩ ⟨_, h'⟩ => h.symm.trans h'

theorem Lim.dist : Lim x a → Lim y b → Tendsto (fun i => dist (x i) (y i)) U (𝓝 (dist a b)) := by
  rintro ⟨hx, rfl⟩ ⟨hy, rfl⟩
  exact tendsto_preDist (Pre.mk x hx) (Pre.mk y hy)

theorem exists_lim (a : UL U o) : ∃ x, Lim x a := by
  obtain ⟨z, hz⟩ := SeparationQuotient.surjective_mk a
  exact ⟨z.val, z.bound, hz⟩

def rep (a : UL U o) := (exists_lim a).choose

theorem lim_rep (a : UL U o) : Lim a.rep a := (exists_lim a).choose_spec

theorem Lim.eq_iff (hx : Lim x a) (hy : Lim y b) :
    a = b ↔ Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ hx.dist hy, tendsto_nhds_unique (hx.dist hy)⟩

theorem Lim.congr_dist (hx : Lim x a)
    (h : Tendsto (fun i => Dist.dist (x i) (y i)) U (𝓝 0)) : Lim y a := by
  obtain ⟨c, hc⟩ := ((Near.of_tendsto h).symm.trans hx.bounded).lim
  rwa [(hx.eq_iff hc).mpr h]

theorem Lim.congr (hx : Lim x a)
    (h : ∀ᶠ i in (U : Filter ι), x i = y i) : Lim y a :=
  hx.congr_dist <| tendsto_const_nhds.congr' (h.mono fun _ hi => (dist_eq_zero.mpr hi).symm)

def base (U : Ultrafilter ι) (o : ∀ i, X i) : UL U o := (Near.refl _).pt

theorem lim_base : Lim o (base U o) := (Near.refl _).lim_pt

instance : Nonempty (UL U o) := ⟨base U o⟩

/-- Countable incompleteness (not just non-principality). -/
class Free (U : Ultrafilter ι) : Prop where
  exists_tendsto : ∃ n : ι → ℕ, Tendsto n U atTop

lemma diagonal [Free U] {P : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in (U : Filter ι), P n i) :
    ∃ d : ι → ℕ, Tendsto d U atTop ∧ ∀ᶠ i in (U : Filter ι), P (d i) i := by
  classical
  obtain ⟨n, hn⟩ := Free.exists_tendsto (U := U)
  refine ⟨fun i => Nat.findGreatest (fun k => P k i) (n i), tendsto_atTop.2 fun j => ?_, ?_⟩
  · filter_upwards [hn.eventually (eventually_ge_atTop j), h j] with _ hi hp
    exact Nat.le_findGreatest hi hp
  · filter_upwards [h 0] with i hi
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le (n i)) hi

lemma Free.of_nat {U : Ultrafilter ℕ} (h : (U : Filter ℕ) ≤ atTop) : Free U :=
  ⟨id, tendsto_id.mono_left h⟩

instance : Free (hyperfilter ℕ) := Free.of_nat Nat.hyperfilter_le_atTop

instance [Free U] : CompleteSpace (UL U o) := by
  let b (j : ℕ) : ℝ := 1 / (j + 1)
  apply Metric.complete_of_convergent_controlled_sequences b (fun j => by dsimp [b]; positivity)
  intro q hq
  obtain ⟨d, hd, hg⟩ := diagonal (U := U) (P := fun k i =>
    ∀ j ∈ Finset.Iic k, dist ((q j).rep i) ((q k).rep i) < b j) fun k =>
      (Finset.eventually_all _).mpr fun j hj =>
        ((q j).lim_rep.dist (q k).lim_rep).eventually_lt_const
          (hq j j k le_rfl (Finset.mem_Iic.mp hj))
  let x := fun i => (q (d i)).rep i
  have hx (j : ℕ) : ∀ᶠ i in (U : Filter ι), dist ((q j).rep i) (x i) ≤ b j := by
    filter_upwards [hg, hd.eventually (eventually_ge_atTop j)] with _ hg' hj
    exact (hg' _ (Finset.mem_Iic.mpr hj)).le
  obtain ⟨a, ha⟩ := ((show Near U _ x from ⟨_, hx 0⟩).symm.trans (q 0).lim_rep.bounded).lim
  exact ⟨a, tendsto_iff_dist_tendsto_zero.mpr <|
    squeeze_zero (fun _ => dist_nonneg)
      (fun j => le_of_tendsto ((q j).lim_rep.dist ha) (hx j))
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

end UL

end OAI.NumberTheory.Transcendence.Schanuel.CAT

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Rays
section

/-!
# Geodesic rays and lines

Scaled Busemann functions and their distance bounds. From completeness
we then get motion toward the ray, with an evolution variational
inequality. On the parallel set of a line, motion defines a group
of isometries with an exact distance formula.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

structure Ray (X : Type*) [MetricSpace X] where
  path : ℝ≥0 → X
  speed : ℝ
  dist_eq (s t : ℝ≥0) : dist (path s) (path t) = dist s t * speed

instance : CoeFun (Ray X) (fun _ => ℝ≥0 → X) := ⟨Ray.path⟩

namespace Ray
variable (r : Ray X)

theorem speed_eq : r.speed = dist (r 0) (r 1) := by
  simpa [NNReal.dist_eq] using (r.dist_eq 0 1).symm

theorem speed_nonneg : 0 ≤ r.speed := r.speed_eq ▸ dist_nonneg

theorem ext {r r' : Ray X} (h : ∀ t, r t = r' t) : r = r' := by
  have hp := funext h
  have hs : r.speed = r'.speed := by rw [speed_eq, speed_eq, h, h]
  cases r
  cases r'
  simp_all

def map {f : X → Y} (hf : Isometry f) : Ray Y where
  path t := f (r t)
  speed := r.speed
  dist_eq s t := (hf.dist_eq _ _).trans (r.dist_eq s t)

end Ray

structure Line (X : Type*) [MetricSpace X] where
  path : ℝ → X
  speed : ℝ
  dist_eq (s t : ℝ) : dist (path s) (path t) = dist s t * speed

instance : CoeFun (Line X) (fun _ => ℝ → X) := ⟨Line.path⟩

namespace Line
variable (r : Line X)

theorem speed_eq : r.speed = dist (r 0) (r 1) := by
  simpa [Real.dist_eq] using (r.dist_eq 0 1).symm

theorem speed_nonneg : 0 ≤ r.speed := r.speed_eq ▸ dist_nonneg

theorem ext {r r' : Line X} (h : ∀ t, r t = r' t) : r = r' := by
  have hp := funext h
  have hs : r.speed = r'.speed := by rw [speed_eq, speed_eq, h, h]
  cases r
  cases r'
  simp_all

def map {f : X → Y} (hf : Isometry f) : Line Y where
  path t := f (r t)
  speed := r.speed
  dist_eq s t := (hf.dist_eq _ _).trans (r.dist_eq s t)

end Line

namespace Ray

variable (r : Ray X)

@[simp] theorem dist_zero (t : ℝ≥0) : dist (r 0) (r t) = t * r.speed := by
  simp [r.dist_eq, NNReal.dist_eq]

/-- Scaled Busemann function, decreasing along the ray. -/
def bus (x : X) : ℝ :=
  r.speed * ⨅ t : ℝ≥0, (dist x (r t) - t * r.speed)

private theorem bdd (x : X) :
    BddBelow (Set.range (fun t : ℝ≥0 => dist x (r t) - t * r.speed)) := by
  refine ⟨-dist (r 0) x, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h := dist_triangle (r 0) x (r t)
  rw [r.dist_zero] at h
  linarith

private theorem lim (x : X) :
    Tendsto (fun t : ℝ≥0 => dist x (r t) - t * r.speed) atTop
      (𝓝 (⨅ t : ℝ≥0, (dist x (r t) - t * r.speed))) := by
  refine tendsto_atTop_ciInf ?_ (r.bdd x)
  intro s t hst
  have h := dist_triangle x (r s) (r t)
  rw [r.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hst))] at h
  linarith

theorem tendsto_bus (x : X) :
    Tendsto (fun t : ℝ≥0 => r.speed * (dist x (r t) - t * r.speed)) atTop (𝓝 (r.bus x)) :=
  (r.lim x).const_mul _

theorem bus_le (x : X) (t : ℝ≥0) :
    r.bus x ≤ r.speed * (dist x (r t) - t * r.speed) :=
  mul_le_mul_of_nonneg_left (ciInf_le (r.bdd x) t) r.speed_nonneg

theorem bus_sub_le (x y : X) :
    r.bus x - r.bus y ≤ r.speed * dist x y := by
  refine le_of_tendsto ((r.tendsto_bus x).sub (r.tendsto_bus y)) (Eventually.of_forall fun t => ?_)
  have hn := r.speed_nonneg
  linear_combination r.speed * dist_triangle x y (r t)

theorem lipschitz_bus : LipschitzWith ⟨r.speed, r.speed_nonneg⟩ r.bus := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨r.bus_sub_le x y, by rw [dist_comm]; exact r.bus_sub_le y x⟩

theorem continuous_bus : Continuous r.bus := r.lipschitz_bus.continuous

@[simp] theorem bus_ray (t : ℝ≥0) : r.bus (r t) = -(t : ℝ) * r.speed ^ 2 := by
  refine tendsto_nhds_unique (r.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with s hs
  rw [r.dist_eq, NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs))]
  ring

@[simp] theorem bus_map {f : X → Y} (hf : Isometry f) (x : X) :
    (r.map hf).bus (f x) = r.bus x := by
  simp [bus, map, hf.dist_eq]

theorem tendsto_sq (x : X) :
    Tendsto (fun t : ℝ≥0 => (dist x (r t) ^ 2 - (t * r.speed) ^ 2) / (2 * t))
      atTop (𝓝 (r.bus x)) := by
  have htop : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.map_coe_atTop.le
  have h := (((r.lim x).pow 2).div_const 2).div_atTop htop
  suffices Tendsto (fun t : ℝ≥0 => (dist x (r t) ^ 2 - (t * r.speed) ^ 2) / (2 * t))
      atTop (𝓝 (r.bus x + 0)) by simpa
  refine ((r.tendsto_bus x).add h).congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 0)] with t (ht : 0 < (t : ℝ))
  field_simp
  ring

theorem dist_sq_lower (x : X) (t : ℝ≥0) :
    (t * r.speed) ^ 2 + 2 * t * r.bus x ≤ dist x (r t) ^ 2 := by
  linear_combination 2 * (t : ℝ) * r.bus_le x t + sq_nonneg (dist x (r t) - t * r.speed)

variable [Space X]

theorem bus_chord (x y : X) (u : I) :
    r.bus (chord x y u) ≤ (1 - (u : ℝ))*r.bus x + u*r.bus y := by
  refine le_of_tendsto_of_tendsto' (r.tendsto_bus _)
    (((r.tendsto_bus x).const_mul _).add ((r.tendsto_bus y).const_mul _)) ?_
  intro t
  have h := dist_chord_le x y (r t) (r t) u
  rw [chord_same] at h
  have hn := r.speed_nonneg
  linear_combination r.speed * h

theorem dist_sq_upper (x : X) (t : ℝ≥0) :
    dist x (r t) ^ 2 ≤ dist x (r 0) ^ 2 + ((t * r.speed)^2 + 2*t*r.bus x) := by
  refine ge_of_tendsto (tendsto_const_nhds.add
    (tendsto_const_nhds.add ((r.tendsto_sq x).const_mul _))) ?_
  filter_upwards [eventually_gt_atTop t] with s hs
  have hs' : (t : ℝ) < s := hs
  have hp : 0 < (s : ℝ) := t.2.trans_lt hs'
  let u : I := ⟨(t : ℝ)/s, unitInterval.div_mem t.2 hp.le hs'.le⟩
  have hut : (u : ℝ) * s = t := div_mul_cancel₀ _ hp.ne'
  have he : r t = chord (r 0) (r s) u := by
    apply eq_chord
    · rw [dist_comm, dist_zero, dist_zero, ← mul_assoc, hut]
    · rw [dist_zero, ← mul_assoc, sub_mul, one_mul, hut, r.dist_eq, NNReal.dist_eq,
          abs_of_nonpos (sub_nonpos.mpr hs'.le), neg_sub]
  rw [he]
  refine (cn _ _ _ _).trans ?_
  rw [dist_zero]
  calc
    _ ≤ dist x (r 0)^2 + u * dist x (r s)^2 -
          (1 - (u : ℝ))*u*(s*r.speed)^2 :=
      by linear_combination mul_nonneg (unitInterval.nonneg u) (sq_nonneg (dist x (r 0)))
    _ = _ := by dsimp [u]; field_simp; ring

end Ray

namespace Line

variable (l : Line X)

def pos : Ray X where
  path t := l t
  speed := l.speed
  dist_eq s t := by rw [l.dist_eq, NNReal.dist_eq, Real.dist_eq]

def neg : Ray X where
  path t := l (-(t : ℝ))
  speed := l.speed
  dist_eq s t := by
    rw [l.dist_eq, NNReal.dist_eq, Real.dist_eq, neg_sub_neg, abs_sub_comm]

@[simp] theorem pos_speed : l.pos.speed = l.speed := rfl
@[simp] theorem neg_speed : l.neg.speed = l.speed := rfl

@[simp] theorem pos_apply (t : ℝ≥0) : l.pos t = l t := rfl
@[simp] theorem neg_apply (t : ℝ≥0) : l.neg t = l (-(t : ℝ)) := rfl

theorem bus_add_nonneg (x : X) : 0 ≤ l.pos.bus x + l.neg.bus x := by
  refine ge_of_tendsto' ((l.pos.tendsto_bus x).add (l.neg.tendsto_bus x)) ?_
  intro t
  rw [pos_apply, neg_apply, pos_speed, neg_speed]
  have h := dist_triangle (l t) x (l (-(t : ℝ)))
  rw [l.dist_eq, Real.dist_eq, sub_neg_eq_add, abs_of_nonneg (by positivity), dist_comm _ x] at h
  have hn := l.speed_nonneg
  linear_combination l.speed * h

def parallel : Set X :=
  {x | l.pos.bus x + l.neg.bus x = 0}

@[simp] theorem pos_bus (t : ℝ) : l.pos.bus (l t) = -t*l.speed^2 := by
  refine tendsto_nhds_unique (l.pos.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t.toNNReal] with s hs
  have hs' : t ≤ s := Real.toNNReal_le_iff_le_coe.mp hs
  rw [pos_speed, pos_apply, l.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs')]
  ring

@[simp] theorem neg_bus (t : ℝ) : l.neg.bus (l t) = t*l.speed^2 := by
  refine tendsto_nhds_unique (l.neg.tendsto_bus _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (-t).toNNReal] with s hs
  have hs' : -t ≤ s := Real.toNNReal_le_iff_le_coe.mp hs
  rw [neg_speed, neg_apply, l.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
  ring

@[simp] theorem mem_parallel (t : ℝ) : l t ∈ l.parallel := by
  simp [parallel]

theorem isClosed_parallel : IsClosed l.parallel :=
  isClosed_eq (l.pos.continuous_bus.add l.neg.continuous_bus) continuous_const

theorem geoconvex_parallel [Space X] : Geoconvex l.parallel := by
  intro x hx y hy t
  simp only [parallel, Set.mem_ofPred_eq] at hx hy ⊢
  refine le_antisymm ?_ (l.bus_add_nonneg _)
  linear_combination l.pos.bus_chord x y t + l.neg.bus_chord x y t +
    (1 - (t : ℝ))*hx + (t : ℝ)*hy

@[simp] theorem map_mem_parallel {f : X → Y} (hf : Isometry f) (x : X) :
    f x ∈ (l.map hf).parallel ↔ x ∈ l.parallel := by
  change (l.pos.map hf).bus _ + (l.neg.map hf).bus _ = 0 ↔ _
  rw [Ray.bus_map, Ray.bus_map]
  exact Iff.rfl

end Line

namespace Ray

/-! ## Motion to infinity

One can prove existence by approximating by long chords. Instead we
take a proximal step with cost the scaled Busemann function. Against
points far out, its variance inequality forces the Busemann drop to
be maximal. -/

variable (r : Ray X)

def cost (t : ℝ≥0) (x p : X) : ℝ :=
  dist x p ^ 2 + 2*t*r.bus p

private theorem cost_lower (t : ℝ≥0) (x p : X) :
    2*t*r.bus x - (t*r.speed)^2 ≤ r.cost t x p := by
  unfold cost
  linear_combination 2*(t:ℝ)*r.bus_sub_le x p + sq_nonneg (dist x p - t*r.speed)

variable [Space X]

private theorem quad_cost (t : ℝ≥0) (x : X) :
    Quad Set.univ (r.cost t x) := by
  intro a _ b _ s
  unfold cost
  linear_combination cn a b s x + 2*(t:ℝ)*r.bus_chord a b s

variable [CompleteSpace X]

theorem cost_min (t : ℝ≥0) (x : X) :
    ∃ p : X, IsMinOn (r.cost t x) Set.univ p := by
  have hb : BddBelow ((r.cost t x) '' Set.univ) := by
    refine ⟨2*t*r.bus x - (t*r.speed)^2, ?_⟩
    rintro _ ⟨p, -, rfl⟩
    exact r.cost_lower t x p
  obtain ⟨p, -, hp⟩ := (r.quad_cost t x).exists_min Geoconvex.univ isClosed_univ.isComplete
    ⟨x, Set.mem_univ _⟩ hb (fun a => isClosed_univ.inter
      (isClosed_le (show Continuous (r.cost t x) by unfold cost; exact ((continuous_const.dist continuous_id).pow 2).add (continuous_const.mul r.continuous_bus))
        (continuous_const (y := a))))
  exact ⟨p, hp⟩

def flow (t : ℝ≥0) (x : X) : X := (r.cost_min t x).choose

private theorem flow_variance (t : ℝ≥0) (x y : X) :
    dist x (r.flow t x)^2 + 2*t*r.bus (r.flow t x) + dist (r.flow t x) y ^ 2 ≤
      dist x y ^ 2 + 2*t*r.bus y :=
  (r.quad_cost t x).variance Geoconvex.univ (Set.mem_univ _) (r.cost_min t x).choose_spec
    (Set.mem_univ _)

omit [CompleteSpace X] [Space X] in
private theorem le_of_mul_lt {a b c : ℝ} (h : ∀ s : ℝ≥0, 2*s*(a-b) ≤ c) : a ≤ b := by
  by_contra! hn
  obtain ⟨s, hs⟩ := exists_gt (max (c / (2*(a-b))) 0)
  obtain ⟨hs', hs0⟩ := max_lt_iff.mp hs
  have hx := (div_lt_iff₀ (show 0 < 2*(a-b) by linarith)).mp hs'
  specialize h ⟨s, hs0.le⟩
  change 2*s*(a-b) ≤ c at h
  linarith

private theorem flow_data (t : ℝ≥0) (x : X) :
    r.bus (r.flow t x) = r.bus x - t*r.speed^2 ∧ dist x (r.flow t x) = t*r.speed := by
  let p := r.flow t x
  change r.bus p = _ ∧ dist x p = _
  have hdrop : r.bus p ≤ r.bus x - t*r.speed^2 := by
    apply le_of_mul_lt (c := dist x (r 0)^2 - (dist x p^2 + 2*t*r.bus p))
    intro s
    have h := r.flow_variance t x (r s)
    rw [bus_ray] at h
    change dist x p^2 + 2*t*r.bus p + dist p (r s)^2 ≤ _ at h
    linear_combination h + r.dist_sq_lower p s + r.dist_sq_upper x s
  have hd2 : dist x p^2 ≤ t*(r.bus x - r.bus p) := by
    have h := r.flow_variance t x x
    rw [dist_self, dist_comm _ x] at h
    change dist x p^2 + 2*t*r.bus p + dist x p^2 ≤ _ at h
    linarith only [h]
  have hn := r.speed_nonneg
  have hs : dist x p ≤ t*r.speed := by
    have hh : dist x p^2 ≤ t*r.speed*dist x p := by
      linear_combination hd2 + (t:ℝ)*r.bus_sub_le x p
    nlinarith only [hh, show 0 ≤ t*r.speed by positivity]
  constructor
  · refine hdrop.antisymm ?_
    linear_combination r.bus_sub_le x p + r.speed*hs
  · refine hs.antisymm ?_
    rcases hn.eq_or_lt with hn|hn
    · rw [← hn, mul_zero]
      exact dist_nonneg
    apply le_of_mul_le_mul_left _ hn
    linear_combination r.bus_sub_le x p + hdrop

@[simp] theorem bus_flow (t : ℝ≥0) (x : X) :
    r.bus (r.flow t x) = r.bus x - t*r.speed^2 := (r.flow_data t x).1

@[simp] theorem dist_flow (t : ℝ≥0) (x : X) :
    dist x (r.flow t x) = t*r.speed := (r.flow_data t x).2

theorem evi (t : ℝ≥0) (x y : X) :
    dist (r.flow t x) y ^ 2 ≤ dist x y ^ 2 + 2*t*(r.bus y - r.bus x) + (t*r.speed)^2 := by
  have h := r.flow_variance t x y
  rw [bus_flow, dist_flow] at h
  linear_combination h

theorem eq_flow {t : ℝ≥0} {x y : X} (hd : dist x y ≤ t*r.speed)
    (hb : r.bus y ≤ r.bus x - t*r.speed^2) : y = r.flow t x := by
  symm
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((r.evi _ _ _).trans ?_) le_rfl
  linear_combination pow_le_pow_left₀ dist_nonneg hd 2 + 2*(t:ℝ)*hb

@[simp] theorem flow_zero (x : X) : r.flow 0 x = x :=
  (r.eq_flow (by simp) (by simp)).symm

theorem flow_add (s t : ℝ≥0) (x : X) :
    r.flow (s + t) x = r.flow t (r.flow s x) := by
  symm
  apply r.eq_flow
  · simpa [add_mul] using dist_triangle x (r.flow s x) (r.flow t (r.flow s x))
  · rw [bus_flow, bus_flow, NNReal.coe_add, add_mul]
    exact le_of_eq (by ring)

@[simp] theorem dist_flow_time (s t : ℝ≥0) (x : X) :
    dist (r.flow s x) (r.flow t x) = dist s t * r.speed := by
  wlog h : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]
    exact this t s (le_of_not_ge h)
  obtain ⟨u, rfl⟩ := exists_add_of_le h
  rw [flow_add, dist_flow, NNReal.dist_eq, NNReal.coe_add]
  rw [show (s:ℝ) - ((s:ℝ) + u) = -(u:ℝ) by ring, abs_neg, abs_of_nonneg (show 0 ≤ (u:ℝ) from u.2)]

theorem dist_flow_le (t : ℝ≥0) (x y : X) :
    dist (r.flow t x) (r.flow t y) ≤ dist x y := by
  refine le_of_sq_le_sq ((r.evi _ _ _).trans ?_) dist_nonneg
  rw [bus_flow, dist_comm x]
  have h := r.evi t y x
  rw [dist_comm y x] at h
  linear_combination h

theorem lipschitz_flow (t : ℝ≥0) : LipschitzWith 1 (r.flow t) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using r.dist_flow_le t x y

@[simp] theorem flow_ray (s t : ℝ≥0) :
    r.flow t (r s) = r (s+t) := by
  symm
  apply r.eq_flow
  · rw [r.dist_eq, NNReal.dist_eq, NNReal.coe_add,
      show (s:ℝ) - ((s:ℝ) + t) = -(t:ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
  · rw [bus_ray, bus_ray, NNReal.coe_add]
    exact le_of_eq (by ring)

theorem flow_map [Space Y] [CompleteSpace Y] {f : X → Y} (hf : Isometry f)
    (t : ℝ≥0) (x : X) :
    (r.map hf).flow t (f x) = f (r.flow t x) := by
  symm
  apply eq_flow
  · rw [hf.dist_eq, dist_flow]
    exact le_rfl
  · rw [bus_map, bus_map, bus_flow]
    exact le_rfl

def fromPoint (x : X) : Ray X where
  path t := r.flow t x
  speed := r.speed
  dist_eq s t := r.dist_flow_time s t x

end Ray

theorem Ray.continuous (r : Ray X) : Continuous r.path :=
  (LipschitzWith.of_dist_le_mul (K := ⟨r.speed, r.speed_nonneg⟩) fun s t => by
    rw [r.dist_eq, mul_comm]
    exact le_rfl).continuous

theorem Line.continuous (l : Line X) : Continuous l.path :=
  (LipschitzWith.of_dist_le_mul (K := ⟨l.speed, l.speed_nonneg⟩) fun s t => by
    rw [l.dist_eq, mul_comm]
    exact le_rfl).continuous

theorem Ray.continuous_flow [Space X] [CompleteSpace X] (r : Ray X) :
    Continuous (fun p : ℝ≥0 × X => r.flow p.1 p.2) :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 r.lipschitz_flow
    (fun x => (r.fromPoint x).continuous)

namespace Line

variable [Space X] [CompleteSpace X] (l : Line X)

/-- Shift along an oriented line direction. On the parallel set,
these contractions form an isometric action. -/
def shift (t : ℝ) : X → X :=
  if 0 ≤ t then l.pos.flow t.toNNReal else l.neg.flow (-t).toNNReal

@[simp] theorem shift_zero (x : X) : l.shift 0 x = x := by simp [shift]

theorem shift_pos (t : ℝ≥0) : l.shift t = l.pos.flow t := by
  simp [shift]

theorem shift_neg (t : ℝ≥0) : l.shift (-(t:ℝ)) = l.neg.flow t := by
  rcases eq_or_ne t 0 with h|h
  · subst t; ext; simp
  · have ht : 0 < (t:ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
    rw [shift, ite_eq_right (by linarith), neg_neg, Real.toNNReal_coe]

theorem signs (t : ℝ) : (∃ s : ℝ≥0, t = s) ∨ (∃ s : ℝ≥0, t = -(s:ℝ)) := by
  rcases le_total 0 t with h|h
  · exact .inl ⟨⟨t, h⟩, rfl⟩
  · exact .inr ⟨⟨-t, neg_nonneg.mpr h⟩, (neg_neg t).symm⟩

@[simp] theorem dist_shift (t : ℝ) (x : X) :
    dist x (l.shift t x) = |t| * l.speed := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos, Ray.dist_flow, pos_speed, abs_of_nonneg (by positivity)]
  · rw [shift_neg, Ray.dist_flow, neg_speed, abs_neg, abs_of_nonneg (by positivity)]

theorem lipschitz_shift (t : ℝ) : LipschitzWith 1 (l.shift t) := by
  unfold shift
  split <;> exact Ray.lipschitz_flow _ _

theorem pos_bus_shift_le (t : ℝ) (x : X) :
    l.pos.bus (l.shift t x) ≤ l.pos.bus x - t*l.speed^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos, Ray.bus_flow, pos_speed]
  · have h := l.pos.bus_sub_le (l.shift (-(s:ℝ)) x) x
    rw [dist_comm, dist_shift, abs_neg, abs_of_nonneg (by positivity), pos_speed] at h
    linear_combination h

theorem neg_bus_shift_le (t : ℝ) (x : X) :
    l.neg.bus (l.shift t x) ≤ l.neg.bus x + t*l.speed^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · have h := l.neg.bus_sub_le (l.shift s x) x
    rw [dist_comm, dist_shift, abs_of_nonneg (by positivity), neg_speed] at h
    linear_combination h
  · rw [shift_neg, Ray.bus_flow, neg_speed, neg_mul]
    exact le_rfl

variable {x y : X}

theorem shift_mem (hx : x ∈ l.parallel) (t : ℝ) : l.shift t x ∈ l.parallel := by
  simp only [parallel, Set.mem_ofPred_eq] at hx ⊢
  linarith [l.bus_add_nonneg (l.shift t x),
    l.neg_bus_shift_le t x, l.pos_bus_shift_le t x]

theorem bus_shift (hx : x ∈ l.parallel) (t : ℝ) :
    l.pos.bus (l.shift t x) = l.pos.bus x - t*l.speed^2 := by
  simp only [parallel, Set.mem_ofPred_eq] at hx
  linarith [l.bus_add_nonneg (l.shift t x),
    l.neg_bus_shift_le t x, l.pos_bus_shift_le t x]

private theorem sq_le (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) y ^ 2 ≤
      dist x y ^ 2 + 2*t*(l.pos.bus y - l.pos.bus x) + (t*l.speed)^2 := by
  rcases signs t with ⟨s, rfl⟩|⟨s, rfl⟩
  · rw [shift_pos]
    exact Ray.evi _ _ _ _
  · rw [shift_neg]
    have h := l.neg.evi s x y
    rw [neg_speed] at h
    simp only [parallel, Set.mem_ofPred_eq] at hx hy
    linear_combination h + 2*(s:ℝ)*hy - 2*(s:ℝ)*hx

theorem shift_add (hx : x ∈ l.parallel) (s t : ℝ) :
    l.shift (s+t) x = l.shift t (l.shift s x) := by
  symm
  apply dist_le_zero.mp
  have h := l.sq_le (l.shift_mem hx s) (l.shift_mem hx (s+t)) t
  have h' := l.sq_le hx (l.shift_mem hx (s+t)) s
  rw [l.bus_shift hx, l.bus_shift hx] at h
  rw [dist_shift, mul_pow |s+t|, sq_abs, l.bus_shift hx] at h'
  refine le_of_sq_le_sq ?_ le_rfl
  linear_combination h + h'

theorem dist_shift_sq (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) y ^ 2 =
      dist x y ^ 2 + 2*t*(l.pos.bus y - l.pos.bus x) + (t*l.speed)^2 := by
  refine (l.sq_le hx hy t).antisymm ?_
  have h := l.sq_le (l.shift_mem hx t) hy (-t)
  rw [← l.shift_add hx, add_neg_cancel, shift_zero, l.bus_shift hx] at h
  linear_combination h

theorem dist_shift_shift (hx : x ∈ l.parallel) (hy : y ∈ l.parallel) (t : ℝ) :
    dist (l.shift t x) (l.shift t y) = dist x y := by
  apply le_antisymm
  · simpa using (l.lipschitz_shift t).dist_le_mul x y
  · simpa [← l.shift_add hx, ← l.shift_add hy] using
      (l.lipschitz_shift (-t)).dist_le_mul (l.shift t x) (l.shift t y)

@[simp] theorem shift_line (s t : ℝ) :
    l.shift t (l s) = l (s+t) := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ?_ le_rfl
  rw [l.dist_shift_sq (l.mem_parallel _) (l.mem_parallel _), l.dist_eq, Real.dist_eq, mul_pow,
      sq_abs, pos_bus, pos_bus]
  exact le_of_eq (by ring)

theorem dist_shift_time (hx : x ∈ l.parallel) (s t : ℝ) :
    dist (l.shift s x) (l.shift t x) = dist s t * l.speed := by
  rw [← l.dist_shift_shift (l.shift_mem hx s) (l.shift_mem hx t) (-s),
      ← l.shift_add hx, ← l.shift_add hx, add_neg_cancel, shift_zero, dist_shift,
      dist_comm s t, Real.dist_eq, sub_eq_add_neg]

theorem continuous_shift : Continuous (fun p : ℝ × X => l.shift p.1 p.2) := by
  unfold shift
  simp only [ite_apply]
  refine Continuous.if_le ?_ ?_ continuous_const continuous_fst ?_
  · have hp : Continuous (fun p : ℝ × X => (p.1.toNNReal, p.2)) := by fun_prop
    simpa only [Function.comp_def] using l.pos.continuous_flow.comp hp
  · have hn : Continuous (fun p : ℝ × X => ((-p.1).toNNReal, p.2)) := by fun_prop
    simpa only [Function.comp_def] using l.neg.continuous_flow.comp hn
  intro p h
  simp [← h]

theorem shift_map [Space Y] [CompleteSpace Y] {f : X → Y} (hf : Isometry f)
    (t : ℝ) (x : X) :
    (l.map hf).shift t (f x) = f (l.shift t x) := by
  unfold shift
  split
  · exact l.pos.flow_map hf _ x
  · exact l.neg.flow_map hf _ x

/-- A single positive return time detects the parallel set. -/
theorem mem_parallel_iff_return {t : ℝ} (ht : 0 < t) :
    x ∈ l.parallel ↔ l.shift (-t) (l.shift t x) = x := by
  refine ⟨fun hx => by rw [← l.shift_add hx, add_neg_cancel, shift_zero], ?_⟩
  intro h
  let u : ℝ≥0 := ⟨t, ht.le⟩
  change l.shift (-(u:ℝ)) (l.shift u x) = x at h
  rw [shift_neg, shift_pos] at h
  have hb := l.neg.bus_flow u (l.pos.flow u x)
  have hp := l.pos.evi u x (l 0)
  have hn := l.neg.evi u (l.pos.flow u x) (l 0)
  rw [h, neg_speed] at hb
  rw [pos_bus, pos_speed] at hp
  rw [h, neg_bus, neg_speed] at hn
  simp only [parallel, Set.mem_ofPred_eq]
  refine le_antisymm ?_ (l.bus_add_nonneg _)
  have hu : 0 < (u : ℝ) := ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*(u:ℝ) by positivity)
  linear_combination hp + hn + 2*(u:ℝ)*hb

end Line

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox
section

/-!
# Uniform approximation by chord patching
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X : Type*} [MetricSpace X] [Space X]
variable {K : Type*} [TopologicalSpace K]

/-- Blend two maps continuously, with variable parameter. -/
def patch (a b : C(K, X)) (t : C(K, I)) : C(K, X) :=
  ⟨fun z => chord (a z) (b z) (t z), continuous_chord a.continuous b.continuous t.continuous⟩

@[simp] theorem patch_apply (a b : C(K, X)) (t : C(K, I)) (z : K) :
    patch a b t z = chord (a z) (b z) (t z) := rfl

variable [CompactSpace K] {S : Set C(K, X)}

/-- Pointwise approximation plus closure under continuous patching
gives uniform approximation. -/
theorem patch_pointwise (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (hn : S.Nonempty) (f : C(K, X))
    (hf : ∀ z : K, ∀ ε > 0, ∃ g ∈ S, dist (f z) (g z) < ε) :
    f ∈ closure S := by
  classical
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  let U (g : S) := {z : K | dist (f z) (g.1 z) < ε/4}
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U
    (fun g => isOpen_lt (f.continuous.dist g.1.continuous) continuous_const)
    (fun z _ => by
      obtain ⟨g, hg, h⟩ := hf z (ε/4) (by positivity)
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, h⟩)
  have claim (T : Finset S) : ∃ g ∈ S, ∀ h ∈ T, ∀ z ∈ U h, dist (f z) (g z) ≤ ε/2 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := hn
      exact ⟨g, hg, by simp⟩
    | @insert a T _ ih =>
      obtain ⟨g, hg, hi⟩ := ih
      let t : C(K, I) := ⟨fun z => Set.projIcc 0 1 zero_le_one
        ((ε/2 - dist (f z) (a.1 z))/(ε/4)), by fun_prop⟩
      refine ⟨patch g a.1 t, hp g hg _ a.2 t, ?_⟩
      intro h hh z hz
      rw [patch_apply]
      rcases Finset.mem_insert.mp hh with rfl|hh
      · change dist (f z) _ < ε/4 at hz
        have ht : t z = 1 := Set.projIcc_of_right_le zero_le_one
          ((le_div_iff₀ (by positivity)).mpr (by linarith))
        rw [ht, chord_one]
        linarith
      specialize hi h hh z hz
      by_cases hnear : dist (f z) (a.1 z) ≤ ε/2
      · have hg' : g z ∈ Metric.closedBall (f z) (ε/2) := by simpa [dist_comm] using hi
        have ha' : a.1 z ∈ Metric.closedBall (f z) (ε/2) := by simpa [dist_comm] using hnear
        rw [dist_comm]
        exact Geoconvex.closedBall _ _ hg' ha' _
      · have ht : t z = 0 := Set.projIcc_of_le_left zero_le_one
          ((div_le_iff₀ (by positivity)).mpr (by linarith))
        rwa [ht, chord_zero]
  obtain ⟨g, hg, h⟩ := claim T
  refine ⟨g, hg, lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine (ContinuousMap.dist_le (by positivity)).mpr fun z => ?_
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ z))
  exact h a ha z hz

theorem patch_dense [Nonempty K] (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (f : C(K, X)) (hf : ∀ z, ContinuousMap.const K (f z) ∈ closure S) :
    f ∈ closure S := by
  have h (z) (ε) (he : 0 < ε) : ∃ g ∈ S, dist (f z) (g z) < ε := by
    obtain ⟨g, hg, h⟩ := Metric.mem_closure_iff.mp (hf z) ε he
    exact ⟨g, hg, (ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const K (f z)) z).trans_lt h⟩
  obtain ⟨g, hg, _⟩ := h (Classical.arbitrary K) 1 one_pos
  exact patch_pointwise hp ⟨g, hg⟩ f h

theorem patch_closed [Nonempty K] (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (hS : IsClosed S)
    (f : C(K, X)) (hf : ∀ z, ContinuousMap.const K (f z) ∈ S) :
    f ∈ S :=
  hS.closure_subset (patch_dense hp f (fun z => subset_closure (hf z)))

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry
section

/-!
# CAT and continuous-family ultralimits

The CAT comparison argument adapts MetricProduct's (see modification
notice and credits in Basic). `LimC` records continuous convergence of
functions; on a compactum, distances converge uniformly if the limit is
continuous.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
    {x y z : ∀ i, X i}

/-- Limits represented eventually inside a sequence of sets. -/
def limSet (s : ∀ i, Set (X i)) : Set (UL U o) :=
  {a | ∃ x, Lim x a ∧ ∀ᶠ i in (U : Filter ι), x i ∈ s i}

lemma ev_choice {Y : ι → Type*} [∀ i, Nonempty (Y i)] {P : ∀ i, Y i → Prop} {l : Filter ι}
    (h : ∀ᶠ i in l, ∃ y, P i y) : ∃ y : ∀ i, Y i, ∀ᶠ i in l, P i (y i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

theorem isClosed_limSet [Free U] (s : ∀ i, Set (X i)) :
    IsClosed (limSet (U := U) (o := o) s) := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => ∃ x ∈ s i, dist (a.rep i) x < 1 / (n + 1 : ℝ)) fun n => by
      obtain ⟨b, ⟨x, hx, hmem⟩, hab⟩ := Metric.mem_closure_iff.mp ha
        (1 / (n + 1 : ℝ)) (by positivity)
      filter_upwards [hmem, (a.lim_rep.dist hx).eventually_lt_const hab] with _ hx h
      exact ⟨_, hx, h⟩
  have (i : ι) : Nonempty (X i) := ⟨o i⟩
  obtain ⟨x, hx⟩ := ev_choice hg
  exact ⟨x, a.lim_rep.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (hx.mono fun _ h => h.2.le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd)), hx.mono fun _ h => h.1⟩

section

variable [∀ i, Space (X i)] {a b : UL U o}

lemma Near.chord (hx : Near U x o) (hy : Near U y o) (t : ι → I) :
    Near U (fun i => chord (x i) (y i) (t i)) o := by
  refine Near.trans ?_ hx
  obtain ⟨C, hC⟩ := hx.trans hy.symm
  exact ⟨C, hC.mono fun i h => (dist_chord_left _ _ (t i)).le.trans
    ((mul_le_of_le_one_left dist_nonneg (t i).2.2).trans h)⟩

instance : Space (UL U o) where
  segment a b t := by
    obtain ⟨x, hx⟩ := a.exists_lim
    obtain ⟨y, hy⟩ := b.exists_lim
    obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded (fun _ => t)).lim
    refine ⟨c, fun d => ?_⟩
    have hd := d.lim_rep
    exact le_of_tendsto_of_tendsto' ((hd.dist hc).pow 2)
      ((((hd.dist hx).pow 2).const_mul _).add (((hd.dist hy).pow 2).const_mul _) |>.sub
        (((hx.dist hy).pow 2).const_mul _))
      (fun _ => cn ..)

lemma Lim.chord (hx : Lim x a) (hy : Lim y b)
    {s : ι → I} {t : I} (ht : Tendsto s U (𝓝 t)) :
    Lim (fun i => chord (x i) (y i) (s i)) (chord a b t) := by
  obtain ⟨c, hc⟩ := (hx.bounded.chord hy.bounded s).lim
  have h := (continuous_subtype_val.tendsto t).comp ht
  refine (eq_chord (a := a) (b := b) (t := t) (z := c) ?_ ?_) ▸ hc
  · exact le_of_tendsto_of_tendsto' (hc.dist hx) (h.mul (hx.dist hy))
      (fun _ => (dist_chord_left ..).le)
  · exact le_of_tendsto_of_tendsto' (hc.dist hy) ((h.const_sub 1).mul (hx.dist hy))
      (fun _ => (dist_chord_right ..).le)

theorem geoconvex_limSet {s : ∀ i, Set (X i)}
    (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i)) :
    Geoconvex (limSet (U := U) (o := o) s) := by
  rintro a ⟨x, hx, hx'⟩ b ⟨y, hy, hy'⟩ t
  refine ⟨_, hx.chord hy tendsto_const_nhds, ?_⟩
  filter_upwards [hs, hx', hy'] with _ h hx hy
  exact h hx hy t

end

variable {K L : Type*} [TopologicalSpace K] [TopologicalSpace L]

/-- Continuous convergence: test with arbitrary convergent inputs. -/
def LimC (f : ∀ i, K → X i) (g : K → UL U o) : Prop :=
  ∀ ⦃s : ι → K⦄ ⦃t⦄, Tendsto s U (𝓝 t) → Lim (fun i => f i (s i)) (g t)

variable {f f' : ∀ i, K → X i} {g g' : K → UL U o}

theorem Lim.limC_const {a : UL U o} (hx : Lim x a) :
    LimC (fun i (_ : K) => x i) (fun _ => a) := fun _ _ _ => hx

theorem LimC.point (h : LimC f g) (t : K) : Lim (fun i => f i t) (g t) :=
  h tendsto_const_nhds

theorem LimC.comp (h : LimC f g) {r : L → K} (hr : Continuous r) :
    LimC (fun i => f i ∘ r) (g ∘ r) :=
  fun _ t ht => h ((hr.tendsto t).comp ht)

theorem LimC.continuous [FirstCountableTopology K] [Free U]
    (h : LimC f g) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun t =>
    Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hn
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently hn
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => ε / 2 < dist (f i (s n)) (f i t)) fun n =>
      ((h.point (s n)).dist (h.point t)).eventually_const_lt
        ((half_lt_self hε).trans_le (hbad n))
  have hh := (h (hs.comp hd)).eq_iff (h.point t) |>.mp rfl
  exact (half_pos hε).not_ge (ge_of_tendsto hh (hg.mono fun _ hi => hi.le))

variable [CompactSpace K]

lemma compact_test {P : ι → K → Prop}
    (h : ∀ (s : ι → K) t, Tendsto s U (𝓝 t) → ∀ᶠ i in (U : Filter ι), P i (s i)) :
    ∀ᶠ i in (U : Filter ι), ∀ t, P i t := by
  by_contra! hn
  have : Nonempty K := ⟨hn.exists.choose_spec.choose⟩
  obtain ⟨s, hs⟩ := ev_choice hn
  obtain ⟨i, h₁, h₂⟩ := (hs.and (h s _ (U.map s).le_nhds_lim)).exists
  exact h₁ h₂

theorem LimC.eventually_lt (h : LimC f g) (h' : LimC f' g') {r : ℝ}
    (hr : ∀ t, dist (g t) (g' t) < r) :
    ∀ᶠ i in (U : Filter ι), ∀ t, dist (f i t) (f' i t) < r :=
  compact_test fun _ t ht => ((h ht).dist (h' ht)).eventually_lt_const (hr t)

theorem LimC.tendstoUniformly_dist (h : LimC f g) (h' : LimC f' g')
    (hg : Continuous g) (hg' : Continuous g') :
    TendstoUniformly (fun i t => dist (f i t) (f' i t)) (fun t => dist (g t) (g' t)) U :=
  Metric.tendstoUniformly_iff.mpr fun ε hε => compact_test fun _ t ht =>
    ((((hg.tendsto t).comp ht).dist ((hg'.tendsto t).comp ht)).dist ((h ht).dist (h' ht)))
      |>.eventually_lt_const (by simpa)

variable [Free U]

theorem isClosed_liftable (s : ∀ i, Set C(K, X i)) :
    IsClosed {a : C(K, UL U o) | ∃ x : ∀ i, C(K, X i),
      LimC (fun i => x i) a ∧ ∀ᶠ i in (U : Filter ι), x i ∈ s i} := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨b, hb, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  simp only [mem_ofPred_eq] at hb
  choose x hL hS using hb
  obtain ⟨d, hd, hg⟩ := diagonal (U := U)
    (P := fun n i => x n i ∈ s i ∧ ∀ j ∈ Finset.Iic n,
      ∀ t, dist (x j i t) (x n i t) < dist (b j) (b n) + 1 / (n + 1 : ℝ))
    fun n => (hS n).and ((Finset.eventually_all _).mpr fun j _ =>
      (hL j).eventually_lt (hL n) fun t =>
        (ContinuousMap.dist_apply_le_dist t).trans_lt
          (lt_add_of_pos_right _ (by positivity)))
  refine ⟨fun i => x (d i) i, ?_, hg.mono fun _ h => h.1⟩
  intro r t ht
  apply (a t).lim_rep.congr_dist
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).exists
  have hj' : dist (a t) (b j t) < ε / 2 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hj
  have hj'' : ∀ᶠ i in (U : Filter ι),
      dist (b j) (b (d i)) + 1 / (d i + 1 : ℝ) < ε / 2 :=
    (tendsto_const_nhds.dist (hlim.comp hd) |>.add
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd)).eventually_lt_const
      (show dist (b j) a + 0 < ε / 2 by simpa)
  filter_upwards [hg, hd.eventually (eventually_ge_atTop j), hj'',
    ((a t).lim_rep.dist (hL j ht)).eventually_lt_const hj'] with i hi hji hj'' hj'
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg]
  exact (dist_triangle _ (x j i (r i)) _).trans_lt
    ((add_lt_add hj' ((hi.2 j (Finset.mem_Iic.mpr hji) _).trans hj'')).trans_eq (add_halves ε))

end UL
end OAI.NumberTheory.Transcendence.Schanuel.CAT

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic
section

/-!
# Tensor-compatible geodesics
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

variable {R : Type*} [GateSystem R] {S : R → Type*} [∀ a, MetricSpace (S a)] [Wires S] {a b : R}

theorem Circuit.run_chord [IsometricGates S] [Space (S a)] [Space (S b)]
    (g : (GateSystem.Gate a b)) (x y : S a) (t : I) :
    run g (chord x y t) = chord (run g x) (run g y) t :=
  (isometry_run g).map_chord x y t

variable [Nice S]

theorem Circuit.chord_pack [Space (S a)] [Space (S b)] [Space (S ((GateSystem.pair a b)))]
    (x y : S a) (u v : S b) (t : I) :
    chord ((Wiring.pack x u)) ((Wiring.pack y v)) t = (Wiring.pack (chord x y t) (chord u v t)) := by
  symm
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.2.1 dist_nonneg)
    rw [sq_pack, dist_chord_left, dist_chord_left, mul_pow, mul_pow, mul_pow, sq_pack, ← mul_add]
  · refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [sq_pack, dist_chord_right, dist_chord_right, mul_pow, mul_pow, mul_pow, sq_pack, ← mul_add]

namespace CAT.Ray

variable (r : Ray (S a)) (s : Ray (S b))

/-- Product ray. -/
def pack (r : Ray (S a)) (s : Ray (S b)) : Ray (S ((GateSystem.pair a b))) where
  path t := (Wiring.pack (r t) (s t))
  speed := √(r.speed ^ 2 + s.speed ^ 2)
  dist_eq p q := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [sq_pack, r.dist_eq, s.dist_eq, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), mul_add]

@[simp] theorem pack_apply (t : ℝ≥0) : (r.pack s) t = (Wiring.pack (r t) (s t)) := rfl

@[simp] theorem pack_speed_sq : (r.pack s).speed ^ 2 = r.speed ^ 2 + s.speed ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem bus_pack (x : S a) (y : S b) :
    (r.pack s).bus ((Wiring.pack x y)) = r.bus x + s.bus y := by
  refine tendsto_nhds_unique ((r.pack s).tendsto_sq _) ?_
  refine ((r.tendsto_sq x).add (s.tendsto_sq y)).congr' (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [pack_apply, sq_pack, mul_pow, mul_pow, mul_pow, pack_speed_sq]
  ring

theorem flow_pack [∀ a, Space (S a)] [∀ a, CompleteSpace (S a)]
    (t : ℝ≥0) (x : S a) (y : S b) :
    (r.pack s).flow t ((Wiring.pack x y)) = (Wiring.pack (r.flow t x) (s.flow t y)) := by
  symm
  apply eq_flow
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.2 (r.pack s).speed_nonneg)
    rw [sq_pack, dist_flow, dist_flow, mul_pow, mul_pow, mul_pow, pack_speed_sq, ← mul_add]
  · rw [bus_pack, bus_pack, bus_flow, bus_flow, pack_speed_sq]
    exact le_of_eq (by ring)

end CAT.Ray

namespace CAT.Line

variable (r : Line (S a)) (s : Line (S b))

/-- Product line. -/
def pack (r : Line (S a)) (s : Line (S b)) : Line (S ((GateSystem.pair a b))) where
  path t := (Wiring.pack (r t) (s t))
  speed := √(r.speed ^ 2 + s.speed ^ 2)
  dist_eq p q := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [sq_pack, r.dist_eq, s.dist_eq, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), mul_add]

@[simp] theorem pack_apply (t : ℝ) : (r.pack s) t = (Wiring.pack (r t) (s t)) := rfl

@[simp] theorem pack_speed_sq : (r.pack s).speed ^ 2 = r.speed ^ 2 + s.speed ^ 2 :=
  Real.sq_sqrt (by positivity)

@[simp] theorem pack_pos : (r.pack s).pos = r.pos.pack s.pos := rfl
@[simp] theorem pack_neg : (r.pack s).neg = r.neg.pack s.neg := rfl

theorem mem_parallel_pack (x : S a) (y : S b) :
    (Wiring.pack x y) ∈ (r.pack s).parallel ↔ x ∈ r.parallel ∧ y ∈ s.parallel := by
  simp only [parallel, Set.mem_ofPred_eq, pack_pos, pack_neg, Ray.bus_pack]
  rw [add_add_add_comm, add_eq_zero_iff_of_nonneg (r.bus_add_nonneg x) (s.bus_add_nonneg y)]

theorem shift_pack [∀ a, Space (S a)] [∀ a, CompleteSpace (S a)]
    (t : ℝ) (x : S a) (y : S b) :
    (r.pack s).shift t ((Wiring.pack x y)) = (Wiring.pack (r.shift t x) (s.shift t y)) := by
  rcases signs t with ⟨u, rfl⟩|⟨u,rfl⟩
  · rw [shift_pos, shift_pos, shift_pos, pack_pos, Ray.flow_pack]
  · rw [shift_neg, shift_neg, shift_neg, pack_neg, Ray.flow_pack]

end CAT.Line

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Tail
section

/-!
# Truncated distances in metric spaces

`tailNorm x y s` (tail fee) measures the L² size of the tail of
the move `x → y` beyond threshold (strike) `s`. Concretely, think of
the distance that would have to be paid to bring `y` within an `s`-wide
strip about `x`. Symmetric in our usage here.

Unlike distance, it can distinguish thin tail from broad distribution.
Unlike an actual strip-containment condition, the estimates of interest
are robust to small (distance) errors.
Crucially one can still *talk* about these tails on limit and subspaces
which need not themselves be lattices.

We do **not** require convergence to zero as `s → ∞`. Writing
`VanishingTail x y` if we do have convergence, this provides useful
closed equivalence classes (tameness).

A key feature on centered metric wire spaces `X` with `MassTail X`:
the *dilution* inequality. `tailNorm_pack_lower_right` and
`tailNorm_pack_lower_left` let us cancel even unrelated auxiliary factors.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel
open scoped unitInterval

open Filter
open scoped Topology

namespace CAT

class Tail (X : Type*) [MetricSpace X] [Space X] where
  /-- Symmetric tail fee at nonnegative strike. Use strike zero for negative inputs. -/
  tailNorm : X → X → ℝ → ℝ
  tailNorm_nonneg (x y : X) (s : ℝ) : 0 ≤ tailNorm x y s
  tailNorm_comm (x y : X) (s : ℝ) : tailNorm x y s = tailNorm y x s
  tailNorm_antitone (x y : X) : Antitone (tailNorm x y)
  tailNorm_of_nonpos (x y : X) {s : ℝ} (hs : s ≤ 0) : tailNorm x y s = dist x y
  tailNorm_lip (x y : X) (s t : ℝ) : |tailNorm x y s - tailNorm x y t| ≤ |s - t|
  tailNorm_triangle (x y z : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tailNorm x z (s + t) ≤ tailNorm x y s + tailNorm y z t
  tailNorm_chord_le (x y z w : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (t : I) :
    tailNorm (chord x y t) (chord z w t) ((1 - (t : ℝ)) * r + t * s) ≤
      (1 - (t : ℝ)) * tailNorm x z r + t * tailNorm y w s

export Tail (tailNorm tailNorm_nonneg tailNorm_comm tailNorm_antitone tailNorm_of_nonpos
  tailNorm_lip tailNorm_triangle tailNorm_chord_le)

class WTail (X : Type*) [MetricSpace X] [Space X] [WSpace X] [Tail X] : Prop where
  tailNorm_wCenter_le (x y : C(Circle, X)) (s : ℝ) :
    tailNorm (wCenter x) (wCenter y) s ≤ ∫ z, tailNorm (x z) (y z) s ∂circleMeasure

export WTail (tailNorm_wCenter_le)

variable {X : Type*} [MetricSpace X] [Space X] [Tail X]

/-- The move from `x` to `y` has vanishing tail. -/
def VanishingTail (x y : X) : Prop :=
  Tendsto (tailNorm x y) atTop (𝓝 0)

@[simp] lemma tailNorm_zero (x y : X) : tailNorm x y 0 = dist x y := tailNorm_of_nonpos _ _ le_rfl

lemma tailNorm_max (x y : X) (s : ℝ) : tailNorm x y (max s 0) = tailNorm x y s := by
  rcases le_total s 0 with h | h
  · rw [max_eq_right h, tailNorm_zero, tailNorm_of_nonpos _ _ h]
  · rw [max_eq_left h]

lemma tailNorm_le_dist (x y : X) (s : ℝ) : tailNorm x y s ≤ dist x y := by
  rw [← tailNorm_max, ← tailNorm_zero]
  exact tailNorm_antitone _ _ (le_max_right _ _)

@[simp] lemma tailNorm_self (x : X) (s : ℝ) : tailNorm x x s = 0 :=
  le_antisymm ((tailNorm_le_dist ..).trans_eq (dist_self _)) (tailNorm_nonneg ..)

lemma dist_le_tailNorm (x y : X) {s : ℝ} (hs : 0 ≤ s) :
    dist x y ≤ tailNorm x y s + s := by
  have h := tailNorm_lip x y s 0
  rw [tailNorm_zero, sub_zero, abs_of_nonneg hs, abs_sub_le_iff] at h
  linarith [h.2]

lemma tailNorm_triangle_right (x y z : X) (s : ℝ) :
    tailNorm x z s ≤ tailNorm x y s + dist y z := by
  simpa only [add_zero, tailNorm_max, tailNorm_zero] using
    tailNorm_triangle x y z (le_max_right s _) (le_refl 0)

lemma tailNorm_triangle_left (x y z : X) (s : ℝ) :
    tailNorm x z s ≤ dist x y + tailNorm y z s := by
  simpa only [zero_add, tailNorm_max, tailNorm_zero] using
    tailNorm_triangle x y z (le_refl 0) (le_max_right s _)

lemma tailNorm_lip_pair (x y z w : X) (s : ℝ) :
    |tailNorm x y s - tailNorm z w s| ≤ dist x z + dist y w := by
  rw [abs_sub_le_iff]
  constructor
  · rw [dist_comm y w]
    linarith [tailNorm_triangle_right x w y s, tailNorm_triangle_left x z w s]
  · rw [dist_comm x z]
    linarith [tailNorm_triangle_right z y w s, tailNorm_triangle_left z x y s]

theorem tendsto_tailNorm
    {α : Type*} {l : Filter α} {x y : α → X} {s : α → ℝ} {z w : X} {t : ℝ}
    (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 w)) (hs : Tendsto s l (𝓝 t)) :
    Tendsto (fun i => tailNorm (x i) (y i) (s i)) l (𝓝 (tailNorm z w t)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy hs ⊢
  have h := (hx.add hy).add hs
  simp only [add_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (tailNorm z w (s i)) _).trans
    (add_le_add (tailNorm_lip_pair ..) (tailNorm_lip ..))

lemma continuous_tailNorm
    {α : Type*} [TopologicalSpace α] {x y : α → X} {s : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hs : Continuous s) :
    Continuous (fun i => tailNorm (x i) (y i) (s i)) :=
  continuous_iff_continuousAt.mpr fun _ => tendsto_tailNorm (hx.tendsto _) (hy.tendsto _) (hs.tendsto _)

lemma tFee_chord_le' (x y z w : X) (s : ℝ) (t : I) :
    tailNorm (chord x y t) (chord z w t) s ≤ (1 - (t : ℝ)) * tailNorm x z s + t * tailNorm y w s := by
  have h := tailNorm_chord_le x y z w (le_max_right s _) (le_max_right s _) t
  rw [← add_mul, sub_add_cancel, one_mul, tailNorm_max, tailNorm_max, tailNorm_max] at h
  exact h

/-- Exact scaling along a segment. -/
lemma tailNorm_chord (x y : X) (s : ℝ) (t : I) :
    tailNorm x (chord x y t) ((t : ℝ) * s) = t * tailNorm x y s := by
  rcases le_total s 0 with h | h
  · rw [tailNorm_of_nonpos _ _ (mul_nonpos_of_nonneg_of_nonpos t.2.1 h),
      tailNorm_of_nonpos _ _ h, dist_comm x, dist_chord_left]
  apply le_antisymm
  · simpa using tailNorm_chord_le x x x y (le_refl 0) h t
  · have h₁ := tailNorm_chord_le x y y y h (le_refl 0) t
    have h₂ := tailNorm_triangle x (chord x y t) y (mul_nonneg t.2.1 h)
      (mul_nonneg (sub_nonneg.mpr t.2.2) h)
    rw [chord_same, tailNorm_self, mul_zero, add_zero, add_zero] at h₁
    rw [add_comm ((t : ℝ)*s), ← add_mul, sub_add_cancel, one_mul] at h₂
    linarith only [h₁, h₂]

end CAT

namespace Circuit
open CAT

variable {R : Type*} [GateSystem R] (X : R → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, Space (X A)] [∀ A, Tail (X A)]

/-- Tail invariance in the monoidal structure. -/
class MassTail : Prop where
  tailNorm_run {A B} (g : (GateSystem.Gate A B)) (x y : X A) (s : ℝ) : tailNorm (run g x) (run g y) s = tailNorm x y s
  tailNorm_pack_right {A B} (x y : X A) (z : X B) (s : ℝ) :
    tailNorm ((Wiring.pack x z)) ((Wiring.pack y z)) s = tailNorm x y s

export MassTail (tailNorm_run tailNorm_pack_right)
@[simp] alias projsch19239p0 := tailNorm_run
@[simp] alias projsch19239p1 := tailNorm_pack_right

variable {X} [MassTail X] {A B : R}

@[simp] lemma tailNorm_pack_left (x : X A) (y z : X B) (s : ℝ) :
    tailNorm ((Wiring.pack x y)) ((Wiring.pack x z)) s = tailNorm y z s := by
  rw [← tailNorm_run swapG, run_swap, run_swap, tailNorm_pack_right]

lemma tailNorm_pack_le (x y : X A) (z w : X B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) (s + t) ≤ tailNorm x y s + tailNorm z w t := by
  simpa using tailNorm_triangle ((Wiring.pack x z)) ((Wiring.pack y z)) ((Wiring.pack y w)) hs ht

variable [IsometricGates X] [Nice X]

/-- Squaring the space for an auxiliary move gains a factor in the
length, without increasing the combined tail. -/
private lemma halve (x y : X A) (z w : X B) (s : ℝ) :
    ∃ (b : R) (z' w' : X b),
      dist z' w' ≤ (3/4) * dist z w ∧
      tailNorm ((Wiring.pack x z')) ((Wiring.pack y w')) s ≤ tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s := by
  refine ⟨_, (Wiring.pack z z), chord ((Wiring.pack w z)) ((Wiring.pack z w)) halfTime, ?_, ?_⟩
  · have h := cn ((Wiring.pack w z)) ((Wiring.pack z w)) halfTime ((Wiring.pack z z))
    rw [dist_pack_right, dist_pack_left, sq_pack, coe_halfTime, dist_comm w z] at h
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    nlinarith only [sq_nonneg (dist z w)]
  · have hz : tailNorm ((Wiring.pack x (Wiring.pack z z))) ((Wiring.pack y (Wiring.pack w z))) s = tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s := by
      rw [← tailNorm_run (invG assocG), run_inv_assoc, run_inv_assoc, tailNorm_pack_right]
    have hw : tailNorm ((Wiring.pack x (Wiring.pack z z))) ((Wiring.pack y (Wiring.pack z w))) s = tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s := by
      rw [← tailNorm_run ((GateSystem.par idG swapG))]
      simp only [run_par, run_swap, run_id, hz]
    have h := tFee_chord_le' ((Wiring.pack x (Wiring.pack z z))) ((Wiring.pack x (Wiring.pack z z))) ((Wiring.pack y (Wiring.pack w z))) ((Wiring.pack y (Wiring.pack z w))) s halfTime
    rw [chord_same, hz, hw, ← add_mul, sub_add_cancel, one_mul] at h
    rw [(isometry_pack_left y).map_chord]
    exact h

/-- Dilution inequality, on dropping right-hand factor. -/
lemma tailNorm_pack_lower_right (x y : X A) (z w : X B) (s : ℝ) :
    tailNorm x y s ≤ tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s := by
  have hb (n : ℕ) : tailNorm x y s ≤ tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s + (3/4)^n * dist z w := by
    induction n generalizing B with
    | zero =>
      simpa [dist_comm w z] using
        tailNorm_triangle_right ((Wiring.pack x z)) ((Wiring.pack y w)) ((Wiring.pack y z)) s
    | succ n ih =>
      obtain ⟨b,z',w',hd,hf⟩ := halve x y z w s
      apply (ih z' w').trans
      rw [pow_succ, mul_assoc]
      exact add_le_add hf (mul_le_mul_of_nonneg_left hd (by positivity))
  have ht : Tendsto (fun n : ℕ => (3/4 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using ge_of_tendsto' (tendsto_const_nhds.add (ht.mul_const (dist z w))) hb

/-- Dilution inequality, on dropping left-hand factor. -/
lemma tailNorm_pack_lower_left (x y : X A) (z w : X B) (s : ℝ) :
    tailNorm z w s ≤ tailNorm ((Wiring.pack x z)) ((Wiring.pack y w)) s := by
  rw [← tailNorm_run swapG ((Wiring.pack x z)), run_swap, run_swap]
  exact tailNorm_pack_lower_right ..

end Circuit

namespace CAT

variable {X : Type*} [MetricSpace X] [Space X] [Tail X] {x y z w : X}

@[simp] lemma VanishingTail.refl (x : X) : VanishingTail x x := by
  change Tendsto (fun s => tailNorm x x s) _ _
  simp

lemma VanishingTail.symm (h : VanishingTail x y) : VanishingTail y x := by
  unfold VanishingTail
  rw [show tailNorm y x = tailNorm x y from funext (tailNorm_comm _ _)]
  exact h

lemma VanishingTail.exists_lt (h : VanishingTail x y) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ tailNorm x y s < ε :=
  ((eventually_gt_atTop (0 : ℝ)).and
    ((show Tendsto _ _ _ from h).eventually (gt_mem_nhds hε))).exists

lemma liquid_of_exists (h : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, tailNorm x y s ≤ ε) : VanishingTail x y := by
  apply tendsto_order.mpr
  constructor
  · exact fun a ha => Eventually.of_forall (fun s => ha.trans_le (tailNorm_nonneg ..))
  · intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨s,hs⟩ := h b hb
    exact (eventually_ge_atTop s).mono fun _ ht => (tailNorm_antitone x y ht).trans_lt (hs.trans_lt hba)

lemma VanishingTail.trans (hxy : VanishingTail x y) (hyz : VanishingTail y z) : VanishingTail x z := by
  apply liquid_of_exists
  intro ε hε
  obtain ⟨s,hs,h₁⟩ := hxy.exists_lt (half_pos hε)
  obtain ⟨t,ht,h₂⟩ := hyz.exists_lt (half_pos hε)
  exact ⟨_, (tailNorm_triangle x y z hs.le ht.le).trans (by linarith)⟩

lemma VanishingTail.chord (hx : VanishingTail x z) (hy : VanishingTail y w) (t : I) :
    VanishingTail (chord x y t) (chord z w t) := by
  unfold VanishingTail at *
  refine squeeze_zero (fun _ => tailNorm_nonneg ..) (fun _ => tFee_chord_le' ..) ?_
  simpa using (hx.const_mul (1 - (t : ℝ))).add (hy.const_mul (t : ℝ))

lemma isClosed_liquid : IsClosed {p : X × X | VanishingTail p.1 p.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x,y⟩ h
  change VanishingTail x y
  apply liquid_of_exists
  intro ε hε
  obtain ⟨⟨z,w⟩, hl, hd⟩ := Metric.mem_closure_iff.mp h (ε/3) (by positivity)
  change VanishingTail z w at hl
  change max (dist x z) (dist y w) < _ at hd
  rw [max_lt_iff] at hd
  obtain ⟨s,-,hs⟩ := hl.exists_lt (show 0 < ε/3 by positivity)
  refine ⟨s, ?_⟩
  linarith [(abs_le.mp (tailNorm_lip_pair x y z w s)).2]

lemma isClosed_liquid_left (x : X) : IsClosed {y | VanishingTail x y} :=
  isClosed_liquid.preimage (continuous_const.prodMk continuous_id)

open MeasureTheory in
lemma VanishingTail.wCenter [WSpace X] [WTail X] (f g : C(Circle, X))
    (h : ∀ z, VanishingTail (f z) (g z)) : VanishingTail (wCenter f) (wCenter g) := by
  refine squeeze_zero (fun _ => tailNorm_nonneg ..) (fun s => tailNorm_wCenter_le f g s) ?_
  rw [← (show (∫ _z : Circle, (0:ℝ) ∂circleMeasure) = 0 by simp)]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => dist (f z) (g z)) ?_ ?_
    (loop_integrable (f.continuous.dist g.continuous)) (Eventually.of_forall h)
  · exact Eventually.of_forall (fun s =>
      (continuous_tailNorm f.continuous g.continuous continuous_const).aestronglyMeasurable)
  · refine Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_
    rw [Real.norm_of_nonneg (tailNorm_nonneg ..)]
    exact tailNorm_le_dist ..

open Circuit

variable {R : Type*} [GateSystem R] {V : R → Type*} [Wires V]
    [∀ A, MetricSpace (V A)] [∀ A, Space (V A)] [∀ A, Tail (V A)] [MassTail V]
    {A B : R}

@[simp] lemma liquid_run_iff (g : (GateSystem.Gate A B)) (x y : V A) : VanishingTail (run g x) (run g y) ↔ VanishingTail x y :=
  by unfold VanishingTail; rw [show tailNorm (run g x) (run g y) = tailNorm x y from funext (tailNorm_run _ _ _)]

lemma VanishingTail.run (g : (GateSystem.Gate A B)) {x y : V A} (h : VanishingTail x y) : VanishingTail (run g x) (run g y) :=
  (liquid_run_iff ..).mpr h

lemma VanishingTail.pack {x y : V A} {z w : V B} (h : VanishingTail x y) (h' : VanishingTail z w) :
    VanishingTail ((Wiring.pack x z)) ((Wiring.pack y w)) := by
  apply VanishingTail.trans (y := (Wiring.pack y z))
  · change Tendsto (fun s => tailNorm ((Wiring.pack x z)) ((Wiring.pack y z)) s) _ _
    simp only [tailNorm_pack_right]
    exact h
  · change Tendsto (fun s => tailNorm ((Wiring.pack y z)) ((Wiring.pack y w)) s) _ _
    simp only [tailNorm_pack_left]
    exact h'

@[simp] lemma liquid_pack_iff [IsometricGates V] [Nice V] (x y : V A) (z w : V B) :
    VanishingTail ((Wiring.pack x z)) ((Wiring.pack y w)) ↔ VanishingTail x y ∧ VanishingTail z w := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.pack h.2⟩
  · exact squeeze_zero (fun s => tailNorm_nonneg x y s) (tailNorm_pack_lower_right x y z w) h
  · exact squeeze_zero (fun s => tailNorm_nonneg z w s) (tailNorm_pack_lower_left x y z w) h

end CAT

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters
section

/-!
# Lifting continuous families; center commutes with ultralimits
-/

section
noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Set Metric Real Filter
open scoped Topology unitInterval

namespace UL

open MeasureTheory

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}

section Estimate

variable [∀ i, WSpace (X i)]
  {a b : C(Circle, UL U o)} {u v : ∀ i, C(Circle, X i)}

omit [∀ i, WSpace (X i)] in
lemma loop_integral_tendsto (h : LimC (fun i => u i) a) (h' : LimC (fun i => v i) b) :
    Tendsto (fun i => ∫ z, dist (u i z) (v i z) ∂circleMeasure) U
      (𝓝 (∫ z, dist (a z) (b z) ∂circleMeasure)) := by
  have hd := h.tendstoUniformly_dist h' a.continuous b.continuous
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hd _ (half_pos hε)] with i hi
  rw [dist_comm, dist_eq_norm_sub,
    ← integral_sub (loop_integrable (a.continuous.dist b.continuous))
      (loop_integrable ((u i).continuous.dist (v i).continuous))]
  exact (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z =>
    by rw [← dist_eq_norm_sub]; exact (hi z).le)).trans_lt (by simpa using half_lt_self hε)

lemma near_wCenter (h : LimC (fun i => u i) a) :
    Near U (fun i => wCenter (u i)) o :=
  Near.of_le_tendsto (loop_integral_tendsto h
    (v := fun i => ContinuousMap.const _ (o i))
    (b := ContinuousMap.const _ (base U o)) lim_base.limC_const)
    (.of_forall fun _ => wCenter_dist_le ..)

lemma estimate_wCenter (h : LimC (fun i => u i) a) (h' : LimC (fun i => v i) b)
    {p p' : UL U o} (hp : Lim (fun i => wCenter (u i)) p)
    (hp' : Lim (fun i => wCenter (v i)) p') :
    dist p p' ≤ ∫ z, dist (a z) (b z) ∂circleMeasure :=
  le_of_tendsto_of_tendsto' (hp.dist hp') (loop_integral_tendsto h h')
    fun _ => dist_wCenter_le ..

end Estimate

variable [Free U] [∀ i, Space (X i)]

section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem exists_limC_mem {s : ∀ i, Set (X i)} (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i))
    (a : C(K, UL U o)) (ha : ∀ t, a t ∈ limSet s) :
    ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a ∧
      ∀ᶠ i in (U : Filter ι), ∀ t, x i t ∈ s i := by
  cases isEmpty_or_nonempty K
  · exact ⟨fun i => ContinuousMap.const _ (o i),
      fun _ t => isEmptyElim t, .of_forall fun _ t => isEmptyElim t⟩
  refine patch_closed ?_ (isClosed_liftable (fun i => {f | ∀ t, f t ∈ s i})) a ?_
  · rintro u ⟨x, hx, hx'⟩ v ⟨y, hy, hy'⟩ t
    refine ⟨fun i => patch (x i) (y i) t,
      (fun _ k hk => (hx hk).chord (hy hk) ((t.continuous.tendsto k).comp hk)), ?_⟩
    filter_upwards [hs, hx', hy'] with _ h hx' hy'
    exact fun k => h (hx' k) (hy' k) _
  · intro t
    obtain ⟨x, hx, hS⟩ := ha t
    exact ⟨fun i => ContinuousMap.const _ (x i), hx.limC_const,
      hS.mono fun _ hi _ => hi⟩

theorem exists_limC (a : C(K, UL U o)) :
    ∃ x : ∀ i, C(K, X i), LimC (fun i => x i) a := by
  obtain ⟨x, hx, -⟩ := exists_limC_mem (.of_forall fun _ => Geoconvex.univ) a
    (fun t => ⟨_, (a t).lim_rep, .of_forall fun _ => mem_univ _⟩)
  exact ⟨x, hx⟩

end

variable [∀ i, WSpace (X i)]

lemma exists_center (a : C(Circle, UL U o)) :
    ∃ p : UL U o, ∀ u : ∀ i, C(Circle, X i), LimC (fun i => u i) a →
      Lim (fun i => wCenter (u i)) p := by
  obtain ⟨v, hv⟩ := exists_limC a
  obtain ⟨p, hp⟩ := (near_wCenter hv).lim
  refine ⟨p, fun u hu => ?_⟩
  obtain ⟨q, hq⟩ := (near_wCenter hu).lim
  have he : p = q := by
    simpa using estimate_wCenter hv hu hp hq
  rwa [he]

instance : WSpace (UL U o) where
  wCenter a := (exists_center a).choose
  wCenter_const p := by
    have h := (exists_center (ContinuousMap.const _ p)).choose_spec
      (fun i => ContinuousMap.const _ (p.rep i)) p.lim_rep.limC_const
    simp only [wCenter_const] at h
    exact h.unique p.lim_rep
  dist_wCenter_le a b := by
    obtain ⟨u, hu⟩ := exists_limC a
    obtain ⟨v, hv⟩ := exists_limC b
    exact estimate_wCenter hu hv
      ((exists_center a).choose_spec u hu) ((exists_center b).choose_spec v hv)

theorem LimC.wCenter {u : ∀ i, C(Circle, X i)} {a : C(Circle, UL U o)}
    (h : LimC (fun i => u i) a) :
    Lim (fun i => wCenter (u i)) (wCenter a) :=
  (exists_center a).choose_spec u h

theorem wClosed_limSet {s : ∀ i, Set (X i)}
    (hs : ∀ᶠ i in (U : Filter ι), Geoconvex (s i))
    (hw : ∀ᶠ i in (U : Filter ι), WClosed (s i)) :
    WClosed (limSet (U := U) (o := o) s) := by
  intro a ha
  obtain ⟨u, hu, hS⟩ := exists_limC_mem hs a ha
  exact ⟨_, hu.wCenter, (hw.and hS).mono fun _ h => h.1 _ h.2⟩

variable {Y Z : ι → Type*}
  [∀ i, MetricSpace (Y i)] [∀ i, Space (Y i)] [∀ i, WSpace (Y i)]
  [∀ i, MetricSpace (Z i)] [∀ i, Space (Z i)] [∀ i, WSpace (Z i)]
  {p : ∀ i, Y i} {q : ∀ i, Z i}

theorem wMap {f : ∀ i, X i → Y i} {g : UL U o → UL U p}
    (hf : ∀ i, WMap (f i)) (hc : Continuous g)
    (h : ∀ ⦃x a⦄, Lim x a → Lim (fun i => f i (x i)) (g a)) : WMap g := by
  refine ⟨hc, fun a b hab => ?_⟩
  obtain ⟨u, hu⟩ := exists_limC a
  let v (i) : C(Circle, Y i) := ⟨_, (hf i).continuous.comp (u i).continuous⟩
  have hv : LimC (fun i => v i) b := by
    intro s t ht
    rw [← hab]
    exact h (hu ht)
  exact ((h hu.wCenter).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (fun _ => rfl))).unique hv.wCenter

theorem wMap₂ {f : ∀ i, X i → Y i → Z i} {g : UL U o → UL U p → UL U q}
    (hf : ∀ i, WMap₂ (f i)) (hc : Continuous (Function.uncurry g))
    (h : ∀ ⦃x y a b⦄, Lim x a → Lim y b →
      Lim (fun i => f i (x i) (y i)) (g a b)) : WMap₂ g := by
  refine ⟨hc, fun a b c hab => ?_⟩
  obtain ⟨u, hu⟩ := exists_limC a
  obtain ⟨v, hv⟩ := exists_limC b
  let w (i) : C(Circle, Z i) :=
    ⟨_, (hf i).continuous.comp ((u i).continuous.prodMk (v i).continuous)⟩
  have hw : LimC (fun i => w i) c := by
    intro s t ht
    rw [← hab]
    exact h (hu ht) (hv ht)
  exact ((h hu.wCenter hv.wCenter).congr
    (.of_forall fun i => (hf i).map (u i) (v i) (w i) (fun _ => rfl))).unique hw.wCenter

end UL
end OAI.NumberTheory.Transcendence.Schanuel.CAT

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.TailFlow
section

/-!
# Tails under ray flows

Contraction, and fee of a ray step independent of starting point.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

open scoped NNReal

private lemma bounded_doubling {α : Type*} (f : α → ℝ) (C : ℝ) (h : ∀ a, f a ≤ C)
    (d : ∀ a, ∃ b, 2 * f a ≤ f b) (a : α) : f a ≤ 0 := by
  let : Nonempty α := ⟨a⟩
  have hb : BddAbove (Set.range f) := ⟨C, Set.forall_mem_range.mpr h⟩
  refine (le_ciSup hb a).trans ?_
  have : (⨆ a, f a) ≤ (⨆ a, f a) / 2 := ciSup_le fun a =>
    let ⟨b, e⟩ := d a
    (le_div_iff₀' zero_lt_two).mpr (e.trans (le_ciSup hb b))
  linarith

variable {X : Type*} [MetricSpace X] [Space X] [CompleteSpace X]

namespace Ray

variable (r : Ray X)

private lemma midpoint_flow (t : ℝ≥0) (x : X) :
    chord x (r.flow (t + t) x) halfTime = r.flow t x := by
  symm
  apply eq_chord
  · rw [dist_comm, dist_flow, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)
  · rw [dist_flow, flow_add, dist_flow, NNReal.coe_add, coe_halfTime]
    exact le_of_eq (by ring)

variable [Tail X]

lemma tailNorm_flow_le (t : ℝ≥0) (x y : X) (s : ℝ) :
    tailNorm (r.flow t x) (r.flow t y) s ≤ tailNorm x y s := by
  refine sub_nonpos.mp (bounded_doubling (fun t => tailNorm (r.flow t x) (r.flow t y) s - tailNorm x y s)
    (dist x y) ?_ ?_ t)
  · exact fun t => (sub_le_self _ (tailNorm_nonneg ..)).trans
      ((tailNorm_le_dist ..).trans (r.dist_flow_le t x y))
  · intro t
    refine ⟨t+t, ?_⟩
    have h := tFee_chord_le' x (r.flow (t+t) x) y (r.flow (t+t) y) s halfTime
    rw [midpoint_flow, midpoint_flow, coe_halfTime] at h
    linear_combination 2 * h

lemma tailNorm_flow_eq (t : ℝ≥0) (x y : X) (s : ℝ) :
    tailNorm x (r.flow t x) s = tailNorm y (r.flow t y) s := by
  refine sub_eq_zero.mp <| abs_nonpos_iff.mp <| bounded_doubling
    (fun p : ℝ≥0 × ℝ => |tailNorm x (r.flow p.1 x) p.2 - tailNorm y (r.flow p.1 y) p.2|)
    (dist x y + dist x y) ?_ ?_ (t,s)
  · exact fun p => (tailNorm_lip_pair ..).trans (add_le_add le_rfl (r.dist_flow_le p.1 x y))
  · rintro ⟨t,s⟩
    refine ⟨(t+t,2*s), ?_⟩
    dsimp only
    have dbl (z : X) : tailNorm z (r.flow (t+t) z) (2*s) = 2 * tailNorm z (r.flow t z) s := by
      have h := tailNorm_chord z (r.flow (t+t) z) (2*s) halfTime
      rw [midpoint_flow, coe_halfTime, show 1/2 * (2*s) = s by ring] at h
      linarith
    rw [dbl, dbl, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]

lemma tailNorm_flow (t : ℝ≥0) (x : X) (s : ℝ) :
    tailNorm x (r.flow t x) s = tailNorm (r 0) (r t) s := by
  rw [r.tailNorm_flow_eq t x (r 0), flow_ray, zero_add]

end Ray

namespace Line

variable [Tail X] (l : Line X)

lemma tailNorm_shift_le (t : ℝ) (x y : X) (s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s ≤ tailNorm x y s := by
  unfold shift
  split <;> exact Ray.tailNorm_flow_le ..

lemma tailNorm_shift_shift {x y : X} (hx : x ∈ l.parallel) (hy : y ∈ l.parallel)
    (t s : ℝ) :
    tailNorm (l.shift t x) (l.shift t y) s = tailNorm x y s := by
  apply le_antisymm (l.tailNorm_shift_le ..)
  simpa only [← l.shift_add hx, ← l.shift_add hy, add_neg_cancel, shift_zero] using
    l.tailNorm_shift_le (-t) (l.shift t x) (l.shift t y) s

lemma tailNorm_shift (t : ℝ) (x : X) (s : ℝ) :
    tailNorm x (l.shift t x) s = tailNorm (l 0) (l t) s := by
  rw [show l t = l.shift t (l 0) by rw [shift_line, zero_add]]
  unfold shift
  split <;> exact Ray.tailNorm_flow_eq ..

end Line

end OAI.NumberTheory.Transcendence.Schanuel.CAT

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter
open scoped unitInterval Topology NNReal

structure StateSpace where
  S : Type → Type 1
  [metric : ∀ X, MetricSpace (S X)]
  [complete : ∀ X, CompleteSpace (S X)]
  [space : ∀ X, Space (S X)]
  [wSpace : ∀ X, WSpace (S X)]
  [disk : ∀ X, DiskSpace (S X)]
  [wires : Wires S]
  [rig : IsometricGates S]
  [nice : Nice S]
  [wet : PreservesInterpolation S]
  alphabet {X : Type} (x : S X) : Alphabet X
  anchor (X : Type) [Alphabet X] (t : ℝ) : S X
  dist_anchor_sq (X : Type) [Alphabet X] (s t : ℝ) :
    dist (anchor X s) (anchor X t) ^ 2 = (s - t) ^ 2 * width X
  anchor_prod (X Y : Type) [Alphabet X] [Alphabet Y] (t : ℝ) :
    anchor (X × Y) t = (Wiring.pack (anchor X t) (anchor Y t))
  run_anchor {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (t : ℝ) :
    run e (anchor X t) = anchor Y t
  healthy {X : Type} [Alphabet X] (l : Line (S X)) :
    (∀ t, l t = anchor X t) → ∀ x, x ∈ l.parallel

  /-- Reading (only used for nonnegative time). -/
  read {X Y : Type} [Alphabet X] (f : X → Y) (t : ℝ) : S X
  dist_read_sq {X Y : Type} [Alphabet X] (f : X → Y) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (read f s) (read f t) ^ 2 = (s - t) ^ 2 * shannon f
  read_zero {X Y : Type} [Alphabet X] (f : X → Y) : read f 0 = anchor X 0
  read_id (X : Type) [Alphabet X] {t : ℝ} (ht : 0 ≤ t) : read (@id X) t = anchor X t
  read_pair {X Y Z W : Type} [Alphabet X] [Alphabet Z] (f : X → Y) (g : Z → W)
    {t : ℝ} (ht : 0 ≤ t) :
    read (Prod.map f g) t = (Wiring.pack (read f t) (read g t))
  run_read {X Y Z : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (f : X → Z)
    {t : ℝ} (ht : 0 ≤ t) :
    run e (read f t) = read (f ∘ e.symm) t
  dist_read_of_refines {X Y Z : Type} [Alphabet X] {f : X → Y} {g : X → Z}
    (h : Refines f g) {t : ℝ} (ht : 0 ≤ t) :
    dist (read f t) (read g t) ^ 2 = t ^ 2 * (shannon f - shannon g)

  /-- Flip (in the intended model, a pair shuffle on the first register).
  Approaching invariance under these isometries detects products. -/
  flipPair {X Y : Type} (n : ℕ) (x : S (X × Y)) : S (X × Y)
  isometry_flipPair {X Y : Type} (n : ℕ) : Isometry (flipPair (X := X) (Y := Y) n)
  wMap_flipPair {X Y : Type} (n : ℕ) : WMap (flipPair (X := X) (Y := Y) n)
  flipPair_pack {X Y Z W : Type} (n : ℕ) (x : S (X × Y)) (z : S (Z × W)) :
    flipPair n (run (Equiv.prodProdProdComm ..) ((Wiring.pack x z))) =
      run (Equiv.prodProdProdComm ..) ((Wiring.pack (flipPair n x) (flipPair n z)))
  tendsto_flipPair_iff {X Y : Type} (x : S (X × Y)) :
    Tendsto (fun n => flipPair n x) atTop (𝓝 x) ↔ ∃ a : S X, ∃ b : S Y, x = (Wiring.pack a b)

instance : CoeFun StateSpace (fun _ => Type → Type 1) := ⟨StateSpace.S⟩

namespace StateSpace

instance fieldsch19319p0 : OAI.schProjectionType (@StateSpace.metric) := @StateSpace.metric
instance fieldsch19319p1 : OAI.schProjectionType (@StateSpace.complete) := @StateSpace.complete
instance fieldsch19319p2 : OAI.schProjectionType (@StateSpace.space) := @StateSpace.space
instance fieldsch19319p3 : OAI.schProjectionType (@StateSpace.wSpace) := @StateSpace.wSpace
instance fieldsch19319p4 : OAI.schProjectionType (@StateSpace.disk) := @StateSpace.disk
instance fieldsch19319p5 : OAI.schProjectionType (@StateSpace.wires) := @StateSpace.wires
instance fieldsch19319p6 : OAI.schProjectionType (@StateSpace.rig) := @StateSpace.rig
instance fieldsch19319p7 : OAI.schProjectionType (@StateSpace.nice) := @StateSpace.nice
instance fieldsch19319p8 : OAI.schProjectionType (@StateSpace.wet) := @StateSpace.wet

variable (A : StateSpace) {X Y : Type}

instance [Alphabet X] : Nonempty (A X) := ⟨A.anchor X 0⟩

instance [Subsingleton X] : Subsingleton (A X) := by
  constructor
  intro x y
  have g : (swapG : (GateSystem.Gate (GateSystem.pair X X) (GateSystem.pair X X))) = idG :=
    Equiv.ext fun _ => Subsingleton.elim (α := X × X) _ _
  have h := sq_pack x y y x
  have s := run_swap x y
  rw [g, run_id] at s
  rw [s, dist_self, dist_comm y x] at h
  apply dist_eq_zero.mp
  nlinarith

theorem unit_subsingleton : Subsingleton (A Unit) := inferInstance

def anchorLine (X : Type) [Alphabet X] : Line (A X) where
  path := A.anchor X
  speed := √(width X)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [A.dist_anchor_sq, mul_pow, Real.dist_eq, sq_abs, Real.sq_sqrt (width_nonneg _)]

@[simp] theorem anchorLine_apply (X : Type) [Alphabet X] (t : ℝ) :
    A.anchorLine X t = A.anchor X t := rfl

@[simp] theorem anchorLine_speed (X : Type) [Alphabet X] :
    (A.anchorLine X).speed = √(width X) := rfl

theorem anchorLine_prod (X Y : Type) [Alphabet X] [Alphabet Y] :
    A.anchorLine (X × Y) = (A.anchorLine X).pack (A.anchorLine Y) :=
  Line.ext (A.anchor_prod X Y)

theorem anchorLine_map [Alphabet X] [Alphabet Y] (e : X ≃ Y) :
    (A.anchorLine X).map (isometry_run e) = A.anchorLine Y :=
  Line.ext (A.run_anchor e)

theorem continuous_anchor (X : Type) [Alphabet X] :
    Continuous (A.anchor X) := (A.anchorLine X).continuous

theorem dist_anchor (X : Type) [Alphabet X] (s t : ℝ) :
    dist (A.anchor X s) (A.anchor X t) = dist s t * √(width X) :=
  (A.anchorLine X).dist_eq s t

theorem parallel [Alphabet X] (x : A X) : x ∈ (A.anchorLine X).parallel :=
  A.healthy _ (fun _ => rfl) x

/-! ## Shift and length -/

def length (x : A X) : ℝ :=
  letI := A.alphabet x;
  -(A.anchorLine X).pos.bus x

def shift (x : A X) (t : ℝ) : A X :=
  letI := A.alphabet x
  (A.anchorLine X).shift t x

theorem length_def [Alphabet X] (x : A X) :
    A.length x = -(A.anchorLine X).pos.bus x := rfl

theorem length_neg [Alphabet X] (x : A X) :
    A.length x = (A.anchorLine X).neg.bus x := by
  rw [length_def]
  have h : (A.anchorLine X).pos.bus x + (A.anchorLine X).neg.bus x = 0 := A.parallel x
  linarith

@[simp] theorem length_anchor (X : Type) [Alphabet X] (t : ℝ) :
    A.length (A.anchor X t) = t * width X := by
  rw [length_neg, ← anchorLine_apply, Line.neg_bus, anchorLine_speed, Real.sq_sqrt (width_nonneg _)]

theorem lipschitz_length (X : Type) :
    LipschitzWith ⟨√(width X), Real.sqrt_nonneg _⟩ (A.length (X := X)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let := A.alphabet x
  rw [length_neg, length_neg]
  exact (A.anchorLine X).neg.lipschitz_bus.dist_le_mul x y

theorem continuous_length : Continuous (A.length (X := X)) :=
  (A.lipschitz_length X).continuous

@[simp] theorem length_pack (x : A X) (y : A Y) :
    A.length ((Wiring.pack x y)) = A.length x + A.length y := by
  let := A.alphabet x
  let := A.alphabet y
  letI : Alphabet (GateSystem.pair X Y) := inferInstanceAs (Alphabet (X × Y))
  rw [length_neg, length_neg, length_neg]
  erw [anchorLine_prod A X Y, Line.pack_neg, Ray.bus_pack]

set_option maxHeartbeats 850000 in
@[simp] theorem length_run (e : X ≃ Y) (x : A X) : A.length (run e x) = A.length x := by
  let := A.alphabet x
  let := A.alphabet (run e x)
  rw [length_neg, length_neg, ← A.anchorLine_map e]
  exact Ray.bus_map (A.anchorLine X).neg (isometry_run (X := A.S) e) x

@[simp] theorem length_chord (x y : A X) (t : I) :
    A.length (chord x y t) = (1 - (t : ℝ)) * A.length x + t * A.length y := by
  let := A.alphabet x
  apply le_antisymm
  · rw [length_neg, length_neg, length_neg]
    exact (A.anchorLine X).neg.bus_chord x y t
  · rw [length_def, length_def, length_def]
    linear_combination (A.anchorLine X).pos.bus_chord x y t

theorem shift_def [Alphabet X] (x : A X) (t : ℝ) :
    A.shift x t = (A.anchorLine X).shift t x := rfl

@[simp] theorem shift_zero (x : A X) : A.shift x 0 = x :=
  letI := A.alphabet x
  (A.anchorLine X).shift_zero x

@[simp] theorem shift_shift (x : A X) (s t : ℝ) : A.shift (A.shift x s) t = A.shift x (s + t) :=
  letI := A.alphabet x
  ((A.anchorLine X).shift_add (A.parallel x) s t).symm

@[simp] theorem shift_anchor (X : Type) [Alphabet X] (s t : ℝ) :
    A.shift (A.anchor X s) t = A.anchor X (s + t) :=
  (A.anchorLine X).shift_line s t

@[simp] theorem length_shift (x : A X) (t : ℝ) :
    A.length (A.shift x t) = A.length x + t * width X := by
  let := A.alphabet x
  rw [length_def, length_def, shift_def, Line.bus_shift _ (A.parallel x), anchorLine_speed,
    Real.sq_sqrt (width_nonneg _)]
  ring

@[simp] theorem dist_shift_shift (x y : A X) (t : ℝ) :
    dist (A.shift x t) (A.shift y t) = dist x y :=
  letI := A.alphabet x
  (A.anchorLine X).dist_shift_shift (A.parallel x) (A.parallel y) t

theorem dist_shift_sq (x y : A X) (s : ℝ) :
    dist (A.shift x s) y ^ 2 =
      dist x y ^ 2 + 2 * s * (A.length x - A.length y) + s ^ 2 * width X := by
  let := A.alphabet x
  rw [length_def, length_def, shift_def, Line.dist_shift_sq _ (A.parallel x) (A.parallel y),
    mul_pow, anchorLine_speed, Real.sq_sqrt (width_nonneg _), neg_sub_neg]

theorem dist_shift_time (x : A X) (s t : ℝ) :
    dist (A.shift x s) (A.shift x t) = dist s t * √(width X) :=
  letI := A.alphabet x
  (A.anchorLine X).dist_shift_time (A.parallel x) s t

theorem isometry_shift (t : ℝ) : Isometry (fun x : A X => A.shift x t) :=
  Isometry.of_dist_eq fun x y => A.dist_shift_shift x y t

theorem continuous_shift :
    Continuous (fun p : A X × ℝ => A.shift p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let := A.alphabet p.1
  exact ((A.anchorLine X).continuous_shift.comp continuous_swap).continuousAt

theorem shift_pack (x : A X) (y : A Y) (t : ℝ) :
    A.shift ((Wiring.pack x y)) t = (Wiring.pack (A.shift x t) (A.shift y t)) := by
  let := A.alphabet x
  let := A.alphabet y
  letI : Alphabet (GateSystem.pair X Y) := inferInstanceAs (Alphabet (X × Y))
  rw [shift_def, shift_def, shift_def]
  erw [anchorLine_prod A X Y, Line.shift_pack]

theorem run_shift (e : X ≃ Y) (x : A X) (t : ℝ) :
    run e (A.shift x t) = A.shift (run e x) t := by
  let := A.alphabet x
  let := A.alphabet (run e x)
  rw [shift_def, shift_def, ← A.anchorLine_map e, Line.shift_map]

/-! ## Reading rays -/

section
variable [Alphabet X]

def readRay (f : X → Y) : Ray (A X) where
  path t := A.read f t
  speed := √(shannon f)
  dist_eq s t := by
    refine (sq_eq_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Real.sqrt_nonneg _))).mp ?_
    rw [A.dist_read_sq f (s := (s : ℝ)) (t := (t : ℝ)) s.2 t.2, mul_pow, NNReal.dist_eq, sq_abs,
      Real.sq_sqrt (shannon_nonneg f)]

@[simp] theorem readRay_speed (f : X → Y) : (A.readRay f).speed = √(shannon f) := rfl

@[simp] theorem readRay_apply (f : X → Y) (t : ℝ≥0) : A.readRay f t = A.read f t := rfl

@[simp] alias projsch19319p6 := read_zero

theorem readRay_id : A.readRay (@id X) = (A.anchorLine X).pos :=
  Ray.ext fun t => A.read_id X t.2

theorem length_read (f : X → Y) {t : ℝ} (ht : 0 ≤ t) :
    A.length (A.read f t) = t * shannon f := by
  rcases ht.eq_or_lt with he | hp
  · rw [← he, read_zero, length_anchor, zero_mul, zero_mul]
  have h := A.dist_read_of_refines (Refines.id (g := f)) ht
  rw [A.read_id X ht, shannon_id] at h
  have h₀ := A.dist_read_sq f le_rfl ht
  rw [A.read_zero] at h₀
  have hs := A.dist_shift_sq (A.anchor X 0) (A.read f t) t
  rw [shift_anchor, zero_add, length_anchor, h, h₀] at hs
  apply mul_left_cancel₀ hp.ne'
  linear_combination hs / 2

end

end StateSpace
end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit
section

/-!
# Transport of tails

Ultralimits, subspaces, rescaling.
-/

section
noncomputable section

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

open Filter
open scoped Topology

namespace UL

variable {ι : Type*} {U : Ultrafilter ι}
    {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, Space (X i)] [∀ i, Tail (X i)]
    {o : ∀ i, X i} {x y : ∀ i, X i} {a b : UL U o}

def tailNormUL (a b : UL U o) (s : ℝ) :=
  limUnder (U : Filter ι) fun i => tailNorm (a.rep i) (b.rep i) s

lemma rep_tailNormUL (a b : UL U o) (s : ℝ) :
    Tendsto (fun i => tailNorm (a.rep i) (b.rep i) s) U (𝓝 (tailNormUL a b s)) := by
  obtain ⟨C,hC⟩ := a.lim_rep.bounded.trans b.lim_rep.bounded.symm
  obtain ⟨q,_,hq⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds'
    (U.map fun i => tailNorm (a.rep i) (b.rep i) s)
    (hC.mono fun _ hi => ⟨tailNorm_nonneg .., (tailNorm_le_dist ..).trans hi⟩)
  exact tendsto_nhds_limUnder ⟨q,hq⟩

lemma lim_tailNormUL (hx : Lim x a) (hy : Lim y b) (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) U (𝓝 (tailNormUL a b s)) := by
  apply (rep_tailNormUL a b s).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun i => tailNorm_lip_pair (a.rep i) (b.rep i) (x i) (y i) s) ?_
  simpa using (a.lim_rep.dist hx).add (b.lim_rep.dist hy)

instance : Tail (UL U o) where
  tailNorm := tailNormUL
  tailNorm_nonneg a b s := ge_of_tendsto' (rep_tailNormUL a b s) (fun _ => tailNorm_nonneg ..)
  tailNorm_comm a b s := tendsto_nhds_unique (rep_tailNormUL a b s)
    ((rep_tailNormUL b a s).congr (fun _ => tailNorm_comm ..))
  tailNorm_antitone a b _ _ h := le_of_tendsto_of_tendsto' (rep_tailNormUL a b _) (rep_tailNormUL a b _)
    (fun _ => tailNorm_antitone _ _ h)
  tailNorm_of_nonpos a b _ h := tendsto_nhds_unique (rep_tailNormUL a b _)
    ((a.lim_rep.dist b.lim_rep).congr (fun _ => (tailNorm_of_nonpos _ _ h).symm))
  tailNorm_lip a b s t := le_of_tendsto' ((rep_tailNormUL a b s).sub (rep_tailNormUL a b t)).abs
    (fun _ => tailNorm_lip ..)
  tailNorm_triangle a b c _ _ hs ht := le_of_tendsto_of_tendsto' (rep_tailNormUL a c _)
    ((rep_tailNormUL a b _).add (rep_tailNormUL b c _)) (fun _ => tailNorm_triangle _ _ _ hs ht)
  tailNorm_chord_le a b c d _ _ hs ht t := le_of_tendsto_of_tendsto'
    (lim_tailNormUL (a.lim_rep.chord b.lim_rep tendsto_const_nhds)
      (c.lim_rep.chord d.lim_rep tendsto_const_nhds) _)
    (((rep_tailNormUL a c _).const_mul _).add ((rep_tailNormUL b d _).const_mul _))
    (fun _ => tailNorm_chord_le _ _ _ _ hs ht t)

lemma Lim.tFee' (hx : Lim x a) (hy : Lim y b)
    {r : ι → ℝ} {s : ℝ} (h : Tendsto r U (𝓝 s)) :
    Tendsto (fun i => tailNorm (x i) (y i) (r i)) U (𝓝 (tailNorm a b s)) := by
  apply (lim_tailNormUL hx hy s).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => tailNorm_lip (x i) (y i) s (r i)) ?_
  simpa using (h.const_sub s).abs

lemma Lim.tailNorm (hx : Lim x a) (hy : Lim y b) (s : ℝ) :
    Tendsto (fun i => tailNorm (x i) (y i) s) U (𝓝 (tailNorm a b s)) :=
  hx.tFee' hy tendsto_const_nhds

open MeasureTheory

instance [Free U] [∀ i, WSpace (X i)] [∀ i, WTail (X i)] :
    WTail (UL U o) where
  tailNorm_wCenter_le f g s := by
    obtain ⟨x,hx⟩ := exists_limC f
    obtain ⟨y,hy⟩ := exists_limC g
    refine le_of_tendsto_of_tendsto' (hx.wCenter.tailNorm hy.wCenter s) ?_
      (fun i => tailNorm_wCenter_le (x i) (y i) s)
    let P : C(Circle, ℝ) := ⟨_, continuous_tailNorm f.continuous g.continuous
      (continuous_const (y := s))⟩
    let p (i) : C(Circle, ℝ) := ⟨_, continuous_tailNorm (x i).continuous (y i).continuous
      (continuous_const (y := s))⟩
    change Tendsto (fun i => ∫ z, p i z ∂circleMeasure) _ (𝓝 (∫ z, P z ∂circleMeasure))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hu : ∀ᶠ i in (U : Filter ι), ∀ z, dist (p i z) (P z) ≤ ε / 2 := by
      refine compact_test fun z w hw => ?_
      have ht : Tendsto (fun i => p i (z i)) U (𝓝 (P w)) := (hx hw).tailNorm (hy hw) s
      exact (ht.dist ((P.continuous.tendsto w).comp hw)).eventually
        (ge_mem_nhds (by simpa using half_pos hε))
    filter_upwards [hu] with i hi
    -- As in UL.loop_integral_tendsto.
    rw [dist_eq_norm_sub, ← integral_sub (loop_integrable (p i).continuous)
      (loop_integrable P.continuous)]
    refine (norm_integral_le_of_norm_le_const (C := ε / 2) (.of_forall fun z => ?_)).trans_lt ?_
    · simpa [← dist_eq_norm_sub] using hi z
    · simpa using half_lt_self hε

end UL

section Scale

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y] [Tail Y]

/-- Pull back from a space measured in units of size `c`. -/
abbrev Tail.ofScale (i : X → Y) {c : ℝ} (hc : 0 < c)
    (hi : ∀ x y, c * dist (i x) (i y) = dist x y) : Tail X where
  tailNorm x y s := c * tailNorm (i x) (i y) (s / c)
  tailNorm_nonneg x y s := mul_nonneg hc.le (tailNorm_nonneg ..)
  tailNorm_comm x y s := congrArg _ (tailNorm_comm ..)
  tailNorm_antitone x y _ _ h := mul_le_mul_of_nonneg_left
    (tailNorm_antitone _ _ (div_le_div_of_nonneg_right h hc.le)) hc.le
  tailNorm_of_nonpos x y s hs := by
    rw [tailNorm_of_nonpos _ _ (div_nonpos_of_nonpos_of_nonneg hs hc.le), hi]
  tailNorm_lip x y s t := by
    rw [← mul_sub, abs_mul, abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left (tailNorm_lip ..) hc.le).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hc, mul_div_cancel₀ _ hc.ne']
  tailNorm_triangle x y z s t hs ht := by
    rw [← mul_add, add_div]
    exact mul_le_mul_of_nonneg_left
      (tailNorm_triangle _ _ _ (div_nonneg hs hc.le) (div_nonneg ht hc.le)) hc.le
  tailNorm_chord_le x y z w r s hr hs t := by
    have ichord (x y : X) : i (chord x y t) = chord (i x) (i y) t := by
      apply eq_chord <;> apply le_of_mul_le_mul_right _ hc <;> rw [mul_comm _ c, hi]
      · rw [dist_chord_left, mul_assoc, mul_comm _ c, hi]
      · rw [dist_chord_right, mul_assoc, mul_comm _ c, hi]
    rw [ichord, ichord, add_div, mul_div_assoc, mul_div_assoc (t : ℝ)]
    refine (mul_le_mul_of_nonneg_left
      (tailNorm_chord_le _ _ _ _ (div_nonneg hr hc.le) (div_nonneg hs hc.le) t) hc.le).trans_eq ?_
    ring

lemma WTail.ofScale [WSpace X] [WSpace Y] [WTail Y]
    (i : X → Y) {c : ℝ} (hc : 0 < c) (hi : ∀ x y, c * dist (i x) (i y) = dist x y)
    (hw : WMap i) :
    letI := Tail.ofScale i hc hi
    WTail X := by
  let := Tail.ofScale i hc hi
  constructor
  intro f g s
  change c * tailNorm _ _ (s/c) ≤ ∫ z, c * tailNorm (i (f z)) (i (g z)) (s/c) ∂circleMeasure
  let F : C(Circle, Y) := ⟨_, hw.continuous.comp f.continuous⟩
  let G : C(Circle, Y) := ⟨_, hw.continuous.comp g.continuous⟩
  rw [hw.map f F (fun _ => rfl), hw.map g G (fun _ => rfl),
    MeasureTheory.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (tailNorm_wCenter_le ..) hc.le

abbrev Tail.ofIsometry (i : X → Y) (hi : Isometry i) : Tail X where
  tailNorm x y := tailNorm (i x) (i y)
  tailNorm_nonneg x y := tailNorm_nonneg _ _
  tailNorm_comm x y := tailNorm_comm _ _
  tailNorm_antitone x y := tailNorm_antitone _ _
  tailNorm_of_nonpos x y s hs := (tailNorm_of_nonpos _ _ hs).trans (hi.dist_eq x y)
  tailNorm_lip x y := tailNorm_lip _ _
  tailNorm_triangle x y z := tailNorm_triangle _ _ _
  tailNorm_chord_le x y z w _ _ hr hs t := by
    rw [hi.map_chord, hi.map_chord]
    exact tailNorm_chord_le _ _ _ _ hr hs t

lemma WTail.ofIsometry [WSpace X] [WSpace Y] [WTail Y]
    (i : X → Y) (hi : Isometry i) (hw : WMap i) :
    letI := Tail.ofIsometry i hi
    WTail X := by
  let := Tail.ofIsometry i hi
  constructor
  intro f g s
  let F : C(Circle, Y) := ⟨_, hw.continuous.comp f.continuous⟩
  let G : C(Circle, Y) := ⟨_, hw.continuous.comp g.continuous⟩
  change tailNorm (i _) (i _) s ≤ _
  rw [hw.map f F (fun _ => rfl), hw.map g G (fun _ => rfl)]
  exact tailNorm_wCenter_le ..

end Scale

end OAI.NumberTheory.Transcendence.Schanuel.CAT

end
end
end
