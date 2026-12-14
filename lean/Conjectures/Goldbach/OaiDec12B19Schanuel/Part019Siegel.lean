import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.KummerExtension
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UnitInterval
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part016MCurveLevel

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
section

/-!
# Nonpositive curvature: paths

Basic CAT(0) API for thermal geometry. No completeness or properness in
`Space`. Uses squared-distance comparison with no chosen parametrization
data in the typeclass. The path `chord` is uniquely determined. Also polarization and
projection onto complete geodesically convex subsets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

/-- CAT(0) comparison: squared distance is strongly convex on chords. -/
class Space (X : Type*) [MetricSpace X] : Prop where
  segment (a b : X) (t : I) : ∃ c : X, ∀ z : X,
    dist z c ^ 2 ≤ (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {X Y : Type*} [MetricSpace X] [Space X] [MetricSpace Y] [Space Y]

/-- Constant speed geodesic parametrization. -/
def chord (a b : X) (t : I) : X :=
  (Space.segment a b t).choose

theorem cn (a b : X) (t : I) (z : X) :
    dist z (chord a b t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + t * dist z b ^ 2 -
      (1 - (t : ℝ)) * t * dist a b ^ 2 :=
  (Space.segment a b t).choose_spec z

variable {a b z : X} {t : I}

/-- Two upper bounds on distances force incidence. -/
theorem eq_chord (ha : dist z a ≤ t * dist a b)
    (hb : dist z b ≤ (1 - (t : ℝ)) * dist a b) : z = chord a b t := by
  apply dist_le_zero.mp
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) le_rfl
  have ha' := pow_le_pow_left₀ dist_nonneg ha 2
  have hb' := pow_le_pow_left₀ dist_nonneg hb 2
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  linear_combination (1 - (t : ℝ)) * ha' + (t : ℝ) * hb'

@[simp] theorem chord_zero (a b : X) : chord a b 0 = a := by
  symm
  exact eq_chord (by simp) (by simp)

@[simp] theorem chord_one (a b : X) : chord a b 1 = b := by
  symm
  exact eq_chord (by simp [dist_comm]) (by simp)

@[simp] theorem chord_same (a : X) (t : I) : chord a a t = a := by
  symm
  exact eq_chord (by simp) (by simp)

private theorem chord_endpoints (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b ∧
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have ha : dist (chord a b t) a ≤ t * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self]
    exact le_of_eq (by ring)
  have hb : dist (chord a b t) b ≤ (1 - (t : ℝ)) * dist a b := by
    rw [dist_comm]
    refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_self, dist_comm b a]
    exact le_of_eq (by ring)
  constructor
  · linarith [dist_triangle_left a b (chord a b t)]
  · linarith [dist_triangle_left a b (chord a b t)]

@[simp] theorem dist_chord_left (a b : X) (t : I) :
    dist (chord a b t) a = t * dist a b := (chord_endpoints a b t).1

@[simp] theorem dist_chord_right (a b : X) (t : I) :
    dist (chord a b t) b = (1 - (t : ℝ)) * dist a b := (chord_endpoints a b t).2

@[simp] theorem chord_symm (a b : X) (t : I) :
    chord a b (σ t) = chord b a t := by
  apply eq_chord
  · rw [dist_chord_right, unitInterval.coe_symm_eq, sub_sub_cancel, dist_comm a b]
  · rw [dist_chord_left, unitInterval.coe_symm_eq, dist_comm a b]

theorem map_chord {f : X → Y} (hf : Isometry f) (a b : X) (t : I) :
    f (chord a b t) = chord (f a) (f b) t := by
  apply eq_chord <;> simp [hf.dist_eq]

@[simp] theorem dist_chord_time (a b : X) (s t : I) :
    dist (chord a b s) (chord a b t) = dist s t * dist a b := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply le_antisymm
  · refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
    rw [dist_chord_left, dist_chord_right, mul_pow |(s : ℝ) - t|, sq_abs]
    exact le_of_eq (by ring)
  · have h := abs_dist_sub_le (chord a b s) (chord a b t) a
    rwa [dist_chord_left, dist_chord_left, ← sub_mul, abs_mul,
      abs_of_nonneg (dist_nonneg (x := a) (y := b))] at h

theorem dist_chord_tip (a b c : X) (t : I) :
    dist (chord a b t) (chord a c t) ≤ t * dist b c := by
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  refine le_of_sq_le_sq ((cn _ _ _ _).trans ?_) (by positivity)
  rw [dist_chord_left, dist_comm _ c]
  have h := cn a b t c
  rw [dist_comm c a, dist_comm c b] at h
  linear_combination (t : ℝ) * h

theorem dist_chord_le (a b c d : X) (t : I) :
    dist (chord a b t) (chord c d t) ≤ (1 - (t : ℝ)) * dist a c + t * dist b d := by
  refine (dist_triangle _ (chord c b t) _).trans (add_le_add ?_ (dist_chord_tip c b d t))
  simpa only [chord_symm, unitInterval.coe_symm_eq] using dist_chord_tip b a c (σ t)

theorem chord_convexComb (a b : X) (r s t : I) :
    chord a b (Set.Icc.convexComb r s t) =
    chord (chord a b r) (chord a b s) t := by
  symm
  apply eq_chord
  · have h := dist_chord_le (chord a b r) (chord a b s) a a t
    rw [chord_same, dist_chord_left, dist_chord_left] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h
  · have h := dist_chord_le (chord a b r) (chord a b s) b b t
    rw [chord_same, dist_chord_right, dist_chord_right] at h
    rw [Set.Icc.coe_convexComb]
    linear_combination h

theorem chord_chord_tip (a b : X) (s t : I) :
    chord a (chord a b s) t = chord a b (s * t) := by
  have h := (chord_convexComb a b 0 s t).symm
  rw [chord_zero] at h
  rw [h]
  congr 1
  ext
  simp [mul_comm]

theorem tendsto_chord {α : Type*} {l : Filter α}
    {f g : α → X} {r : α → I}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hr : Tendsto r l (𝓝 t)) :
    Tendsto (fun i => chord (f i) (g i) (r i)) l (𝓝 (chord a b t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h :
      Tendsto (fun i => ((1 - (r i : ℝ)) * dist (f i) a + r i * dist (g i) b) +
        dist (r i) t * dist a b) l (𝓝 0) := by
    have hr' := (continuous_subtype_val.tendsto t).comp hr
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hr').mul
      (tendsto_iff_dist_tendsto_zero.mp hf) |>.add
      (hr'.mul (tendsto_iff_dist_tendsto_zero.mp hg))).add
      ((tendsto_iff_dist_tendsto_zero.mp hr).mul_const (dist a b))
  refine squeeze_zero (fun _ => dist_nonneg) ?_ h
  intro i
  exact (dist_triangle _ (chord a b (r i)) _).trans
    (add_le_add (dist_chord_le _ _ _ _ _) (dist_chord_time a b (r i) t).le)

theorem continuous_chord {α : Type*} [TopologicalSpace α]
    {f g : α → X} {r : α → I}
    (hf : Continuous f) (hg : Continuous g) (hr : Continuous r) :
    Continuous (fun i => chord (f i) (g i) (r i)) :=
  continuous_iff_continuousAt.mpr fun x => tendsto_chord (hf.tendsto x) (hg.tendsto x) (hr.tendsto x)

def halfTime : I := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem coe_halfTime : (halfTime : ℝ) = 1 / 2 := rfl
@[simp] theorem symm_halfTime : σ halfTime = halfTime := by ext; simp; norm_num

theorem chord_halfTime_symm (a b : X) : chord a b halfTime = chord b a halfTime := by
  simpa only [symm_halfTime] using chord_symm a b halfTime

/-- Closed under geodesic segments. -/
def Geoconvex (s : Set X) : Prop :=
  ∀ ⦃a : X⦄, a ∈ s → ∀ ⦃b : X⦄, b ∈ s → ∀ t, chord a b t ∈ s

namespace Geoconvex

variable {s u : Set X}

theorem univ : Geoconvex (Set.univ : Set X) :=
  fun _ _ _ _ _ => Set.mem_univ _

theorem inter (hs : Geoconvex s) (hu : Geoconvex u) : Geoconvex (s ∩ u) :=
  fun _ ha _ hb t => ⟨hs ha.1 hb.1 t, hu ha.2 hb.2 t⟩

theorem iInter {ι : Sort*} {S : ι → Set X} (h : ∀ i, Geoconvex (S i)) :
    Geoconvex (⋂ i, S i) := by
  intro a ha b hb t
  simp only [Set.mem_iInter] at *
  exact fun i => h i (ha i) (hb i) t

theorem closure (hs : Geoconvex s) : Geoconvex (closure s) := by
  intro a ha b hb t
  refine map_mem_closure₂ (f := fun x y => chord x y t) ?_ ha hb (fun _ hx _ hy => hs hx hy t)
  unfold Function.uncurry
  exact continuous_chord continuous_fst continuous_snd continuous_const

/-- Any isometric copy whose image is geoconvex inherits CAT comparison. -/
theorem of_range {Z : Type*} [MetricSpace Z] {f : Z → X}
    (h : Geoconvex (Set.range f)) (hf : Isometry f) : Space Z where
  segment a b t := by
    obtain ⟨c, hc⟩ := h (Set.mem_range_self a) (Set.mem_range_self b) t
    refine ⟨c, fun z => ?_⟩
    simpa only [← hc, hf.dist_eq] using cn (f a) (f b) t (f z)

theorem space (hs : Geoconvex s) : Space s :=
  of_range (by simpa) isometry_subtype_coe

theorem range_iso {f : Y → X} (hf : Isometry f) :
    Geoconvex (Set.range f) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
  exact ⟨_, map_chord hf a b t⟩

theorem closedBall (x : X) (r : ℝ) : Geoconvex (Metric.closedBall x r) := by
  intro a ha b hb t
  rw [Metric.mem_closedBall] at *
  have h := dist_chord_le a b x x t
  rw [chord_same] at h
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination h + (1 - (t : ℝ)) * ha + (t : ℝ) * hb

theorem equalizer {f g : X → Y} (hf : Isometry f) (hg : LipschitzWith 1 g) :
    Geoconvex {x | f x = g x} := by
  intro a ha b hb t
  simp only [Set.mem_ofPred_eq] at *
  rw [map_chord hf]
  symm
  apply eq_chord
  · rw [hf.dist_eq, ha]
    simpa using hg.dist_le_mul (chord a b t) a
  · rw [hf.dist_eq, hb]
    simpa using hg.dist_le_mul (chord a b t) b

theorem fixed {f : X → X} (hf : LipschitzWith 1 f) :
    Geoconvex {x | f x = x} := by
  simpa [eq_comm] using equalizer isometry_id hf

end Geoconvex

theorem val_chord {s : Set X} [Space s] (a b : s) (t : I) :
    ((chord a b t : s) : X) = chord (a : X) b t :=
  map_chord isometry_subtype_coe a b t

/-- Polarization on two directed chords. -/
def cross (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

omit [Space X] in
theorem cross_symm (a b c d : X) : cross a b c d = cross c d a b := by
  simp only [cross]
  rw [dist_comm a d, dist_comm b c, dist_comm a c, dist_comm b d]
  ring

omit [Space X] in
theorem cross_neg (a b c d : X) : cross a b d c = -cross a b c d := by
  simp only [cross]; ring

omit [Space X] in
@[simp] theorem cross_self (a b : X) : cross a b a b = dist a b ^ 2 := by
  simp only [cross, dist_self, dist_comm b a]
  ring

omit [Space X] in
theorem cross_add (a b c d m : X) :
    cross a b c d = cross a b c m + cross a b m d := by
  simp only [cross]; ring

theorem cn_joint (a b c d : X) (t : I) :
    dist (chord a c t) (chord b d t) ^ 2 ≤
    (1 - (t : ℝ)) ^ 2 * dist a b ^ 2 + (t : ℝ) ^ 2 * dist c d ^ 2 +
      2 * (1 - (t : ℝ)) * t * cross a b c d := by
  refine (cn _ _ _ _).trans ?_
  rw [dist_comm _ b, dist_comm _ d]
  have hb := cn a c t b
  have hd := cn a c t d
  rw [dist_comm b a] at hb
  rw [dist_comm d a, dist_comm d c] at hd
  unfold cross
  have h0 := unitInterval.nonneg t
  have h1 := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * hb + (t : ℝ) * hd

private theorem polar {A B c : ℝ} (a : 0 < A) (b : 0 < B)
    (h : ∀ t : I, 0 ≤ (1 - (t : ℝ)) ^ 2 * A ^ 2 + (t : ℝ) ^ 2 * B ^ 2 +
      2 * (1 - (t : ℝ)) * t * -c) : c ≤ A * B := by
  let t : I := ⟨A / (A+B), unitInterval.div_mem a.le (by positivity) (by linarith)⟩
  specialize h t
  dsimp [t] at h
  field_simp at h
  apply le_of_mul_le_mul_left _ (show 0 < 2*A*B by positivity)
  linear_combination h

theorem cross_le (a b c d : X) : cross a b c d ≤ dist a b * dist c d := by
  by_cases hab : a = b
  · subst b; simp only [cross, dist_self]; exact le_of_eq (by ring)
  by_cases hcd : c = d
  · subst d; simp only [cross, dist_self]; exact le_of_eq (by ring)
  refine polar (dist_pos.mpr hab) (dist_pos.mpr hcd) ?_
  intro t
  rw [dist_comm c d, ← cross_neg]
  exact (sq_nonneg _).trans (cn_joint _ _ _ _ _)

theorem abs_cross_le (a b c d : X) : |cross a b c d| ≤ dist a b * dist c d := by
  refine abs_le.mpr ⟨neg_le.mp ?_, cross_le _ _ _ _⟩
  rw [← cross_neg, dist_comm c d]
  exact cross_le _ _ _ _

/-- Same chord inequality as squared distance. -/
def Quad (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → ∀ t : I,
    f (chord a b t) ≤ (1 - (t : ℝ)) * f a + t * f b -
      (1 - (t : ℝ)) * t * dist a b ^ 2

variable {s : Set X} {f : X → ℝ}

theorem quad_dist (s : Set X) (z : X) : Quad s (fun a => dist z a ^ 2) :=
  fun a _ b _ t => cn a b t z

theorem Quad.variance (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) :
    f a + dist a b ^ 2 ≤ f b := by
  suffices f a + (1 - 0) * dist a b ^ 2 ≤ f b by simpa using this
  refine le_of_tendsto (show Tendsto (fun t : ℝ => f a + (1 - t) * dist a b ^ 2)
    (𝓝[>] 0) (𝓝 (f a + (1 - 0) * dist a b ^ 2)) from
    (Continuous.continuousWithinAt (by fun_prop))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
  let t' : I := ⟨t, (show 0 < t from ht).le, ht'⟩
  have hh := (h (hs ha hb t')).trans (hf ha hb t')
  apply le_of_mul_le_mul_left _ (show 0 < t from ht)
  dsimp [t'] at hh
  linear_combination hh

theorem Quad.exists_min (hf : Quad s f) (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty)
    (hb : BddBelow (f '' s)) (hclosed : ∀ r, IsClosed {x ∈ s | f x ≤ r}) :
    ∃ a ∈ s, IsMinOn f s a := by
  let l := sInf (f '' s)
  have hl {x} (hx : x ∈ s) : l ≤ f x := csInf_le hb ⟨x, hx, rfl⟩
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_tendsto_sInf (hne.image f) hb
  choose x hx heq using hr'
  have hx' : Tendsto (fun n => f (x n)) atTop (𝓝 l) := by simpa only [heq]
  have hcau : CauchySeq x := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hx'.eventually
      (gt_mem_nhds (show l < l + ε^2/4 from lt_add_of_pos_right _ (by positivity))))
    change ∀ n ≥ N, f (x n) < _ at hN
    refine ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    have h := (hl (hs (hx m) (hx n) halfTime)).trans (hf (hx m) (hx n) halfTime)
    rw [coe_halfTime] at h
    linarith only [h, hN m hm, hN n hn]
  obtain ⟨a, ha, hxa⟩ := hc _ hcau (le_principal_iff.mpr (show ∀ᶠ n in atTop, x n ∈ s
    from Eventually.of_forall hx))
  have ha' : f a ≤ l := by
    refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
    refine ((hclosed b).mem_of_tendsto (show Tendsto x atTop (𝓝 a) from hxa) ?_).2
    filter_upwards [hx'.eventually (ge_mem_nhds hb)] with n hn
    exact ⟨hx n, hn⟩
  exact ⟨a, ha, isMinOn_iff.mpr fun y hy => ha'.trans (hl hy)⟩

theorem Quad.unique (hf : Quad s f) (hs : Geoconvex s)
    (ha : a ∈ s) (h : IsMinOn f s a) (hb : b ∈ s) (hle : f b ≤ f a) : b = a := by
  symm
  apply dist_le_zero.mp
  nlinarith [hf.variance hs ha h hb]

/-- Pythagorean projection. -/
structure Projects (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  sq_le : ∀ ⦃y⦄, y ∈ s → dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

omit [Space X] in
theorem Projects.dist_le {x p y : X} (h : Projects s x p) (hy : y ∈ s) :
    dist x p ≤ dist x y :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (h.sq_le hy)) dist_nonneg

omit [Space X] in
theorem Projects.unique {x p y : X} (h : Projects s x p) (hy : y ∈ s)
    (hle : dist x y ≤ dist x p) : y = p := by
  symm
  apply dist_le_zero.mp
  nlinarith [h.sq_le hy, dist_nonneg (x:=x) (y:=y)]

theorem Projects.contract {x p y q : X} (h : Projects s x p) (h' : Projects s y q) :
    dist p q ≤ dist x y := by
  have ha := h.sq_le h'.mem
  have hb := h'.sq_le h.mem
  rw [dist_comm q p] at hb
  have hc := cross_le x y p q
  unfold cross at hc
  nlinarith [dist_nonneg (x:=x) (y:=y)]

/-- Defaults to the input if no strong projection exists. -/
def project (s : Set X) (x : X) : X := by
  classical
  exact if h : ∃ p, Projects s x p then h.choose else x

theorem Geoconvex.projects (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) (x : X) : Projects s x (project s x) := by
  have hex : ∃ p, Projects s x p := by
    have hb : BddBelow ((fun y => dist x y ^ 2) '' s) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨_, -, rfl⟩
      exact sq_nonneg _
    obtain ⟨p, hp, h⟩ := (quad_dist s x).exists_min hs hc hne hb (fun r =>
      hc.isClosed.inter (isClosed_le (show Continuous (fun y => dist x y ^ 2) by fun_prop)
        (continuous_const (y := r))))
    exact ⟨p, hp, fun _ hy => (quad_dist s x).variance hs hp h hy⟩
  rw [project, dite_eq_left hex]
  exact hex.choose_spec

omit [Space X] in
theorem project_self {x : X} (h : x ∈ s) : project s x = x := by
  unfold project
  split
  · rename_i hp
    exact (hp.choose_spec.unique h (by simp)).symm
  · rfl

theorem Geoconvex.lipschitz_project (hs : Geoconvex s)
    (hc : IsComplete s) (hne : s.Nonempty) : LipschitzWith 1 (project s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa using (hs.projects hc hne x).contract (hs.projects hc hne y)

end OAI.NumberTheory.Transcendence.Schanuel.CAT

namespace Isometry

export OAI.NumberTheory.Transcendence.Schanuel.CAT (map_chord)

end Isometry

end
end
end

-- OAI.Analysis.Harmonic.CircleMeasure
section

/-!
# Haar probability measure on Circle and circle averages
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter MeasureTheory
open scoped Topology ComplexConjugate

scoped instance : MeasurableSpace Circle := inferInstanceAs (MeasurableSpace (sphere (0 : ℂ) 1))
scoped instance : BorelSpace Circle := inferInstanceAs (BorelSpace (sphere (0 : ℂ) 1))

local instance circleFactPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Haar probability measure on Circle. -/
def circleMeasure : Measure Circle := AddCircle.haarAddCircle.map (AddCircle.homeomorphCircle Real.two_pi_pos.ne')

instance : IsProbabilityMeasure circleMeasure :=
  (Measure.isProbabilityMeasure_map_iff ((AddCircle.homeomorphCircle Real.two_pi_pos.ne')).continuous.measurable.aemeasurable).mpr inferInstance

instance : circleMeasure.IsHaarMeasure := by
  have hm : MeasurePreserving (AddCircle.homeomorphCircle Real.two_pi_pos.ne') AddCircle.haarAddCircle circleMeasure :=
    ⟨((AddCircle.homeomorphCircle Real.two_pi_pos.ne')).continuous.measurable, rfl⟩
  have : circleMeasure.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := ((AddCircle.homeomorphCircle Real.two_pi_pos.ne')).surjective z
    rw [← hm.map_eq, Measure.map_map (by fun_prop) hm.measurable]
    have he : (fun y ↦ (AddCircle.homeomorphCircle Real.two_pi_pos.ne') x * y) ∘ (AddCircle.homeomorphCircle Real.two_pi_pos.ne') = (AddCircle.homeomorphCircle Real.two_pi_pos.ne') ∘ (x + ·) :=
      funext (fun y ↦ by simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add])
    rw [he, (hm.comp (measurePreserving_add_left _ x)).map_eq, hm.map_eq]
  exact ⟨⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_circleMeasure (f : Circle → E) :
    ∫ z, f z ∂circleMeasure =
    (2 * π)⁻¹ • ∫ t in 0..(2 * π), f (Circle.exp t) := by
  rw [circleMeasure, ((AddCircle.homeomorphCircle Real.two_pi_pos.ne')).measurableEmbedding.integral_map, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ 0]
  simp_rw [zero_add, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul]

theorem avg_eq_integral (f : ℂ → E) (c : ℂ) (r : ℝ) :
    circleAverage f c r = ∫ z : Circle, f (c + ↑r * (z : ℂ)) ∂circleMeasure := by
  rw [integral_circleMeasure]
  rfl

theorem avg_eq_integral_one (f : ℂ → E) :
    circleAverage f 0 1 = ∫ z : Circle, f ↑z ∂circleMeasure := by
  simp [avg_eq_integral]

end OAI.Analysis.Harmonic

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Smoothing
section

/-!
# Smoothing whole-level Siegel units
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato

open scoped Classical

/-- Integer c suitable for smoothing the Siegel units at torsion points of order n. -/
def Smooths (c n : ℕ) := 1 < c ∧ c.Coprime (6 * n)

lemma Smooths.pos {c n : ℕ} (h : Smooths c n) : 0 < c :=
  Nat.zero_lt_one.trans h.1

lemma Smooths.coprime {c n : ℕ} (h : Smooths c n) : c.Coprime n :=
  h.2.of_dvd_right (dvd_mul_left n 6)

lemma Smooths.of_dvd {c m n : ℕ} (h : Smooths c n) (d : m ∣ n) : Smooths c m :=
  ⟨h.1, h.2.of_dvd_right (mul_dvd_mul_left _ d)⟩

lemma Smooths.mul_pow {c p n : ℕ} (h : Smooths c n) (d : p ∣ n) (k : ℕ) :
    Smooths c (n * p ^ k) := by
  refine ⟨h.1, ?_⟩
  rw [← mul_assoc]
  exact h.2.mul_right ((h.of_dvd d).coprime.pow_right k)

end OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
section

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

open Metric MeasureTheory

class WSpace (X : Type*) [MetricSpace X] where
  wCenter : C(Circle, X) → X
  wCenter_const (x : X) : wCenter (ContinuousMap.const _ x) = x
  dist_wCenter_le (u v : C(Circle, X)) :
    dist (wCenter u) (wCenter v) ≤ ∫ z, dist (u z) (v z) ∂circleMeasure

export WSpace (wCenter wCenter_const dist_wCenter_le)
@[simp] alias projsch19144p0 := WSpace.wCenter_const

variable {X Y Z : Type*}
  [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y] [MetricSpace Z] [WSpace Z]

/-- Map respecting centers. -/
structure WMap (f : X → Y) : Prop where
  continuous : Continuous f
  map (u : C(Circle, X)) (v : C(Circle, Y)) (h : ∀ z, f (u z) = v z) :
    f (wCenter u) = wCenter v

theorem WMap.comp {g : Y → Z} {f : X → Y} (hg : WMap g) (hf : WMap f) :
    WMap (g ∘ f) where
  continuous := hg.continuous.comp hf.continuous
  map u v h := by
    let w : C(Circle, Y) := ⟨_, hf.continuous.comp u.continuous⟩
    rw [Function.comp_apply, hf.map u w (fun _ => rfl)]
    exact hg.map w v h

/-- Bivariate version respecting paired interpolation. -/
structure WMap₂ (f : X → Y → Z) : Prop where
  continuous : Continuous (Function.uncurry f)
  map (u : C(Circle, X)) (v : C(Circle, Y)) (w : C(Circle, Z))
    (h : ∀ z, f (u z) (v z) = w z) : f (wCenter u) (wCenter v) = wCenter w

/-- Subspace preserved by centers. -/
def WClosed (s : Set X) : Prop :=
  ∀ u : C(Circle, X), (∀ z, u z ∈ s) → wCenter u ∈ s

abbrev WClosed.space {s : Set X} (h : WClosed s) : WSpace s where
  wCenter u :=
    let v : C(Circle, X) := ⟨_, continuous_subtype_val.comp u.continuous⟩
    ⟨wCenter v, h _ (fun z => (u z).property)⟩
  wCenter_const x := Subtype.ext (wCenter_const (x : X))
  dist_wCenter_le _ _ := dist_wCenter_le _ _

theorem WClosed.wMap_val {s : Set X} (h : WClosed s) :
    letI := h.space
    WMap (fun x : s => (x : X)) := by
  let := h.space
  refine ⟨continuous_subtype_val, fun u v huv => ?_⟩
  let w : C(Circle, X) := ⟨_, continuous_subtype_val.comp u.continuous⟩
  exact show wCenter w = wCenter v from congrArg _ (ContinuousMap.ext huv)

theorem wCenter_dist_le (u : C(Circle, X)) (x : X) :
    dist (wCenter u) x ≤ ∫ z, dist (u z) x ∂circleMeasure := by
  simpa using dist_wCenter_le u (ContinuousMap.const _ x)

theorem loop_integrable {f : Circle → ℝ} (hf : Continuous f) :
    Integrable f circleMeasure := by
  simpa using hf.continuousOn.integrableOn_compact (μ := circleMeasure)
    (isCompact_univ (X := Circle))

theorem lipschitz_wCenter : LipschitzWith 1 (wCenter (X := X)) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  refine (dist_wCenter_le u v).trans ?_
  calc
    _ ≤ ∫ _z : Circle, dist u v ∂circleMeasure :=
      integral_mono (loop_integrable (u.continuous.dist v.continuous))
        (integrable_const _) (fun z => ContinuousMap.dist_apply_le_dist z)
    _ = _ := by simp

theorem continuous_wCenter : Continuous (wCenter (X := X)) :=
  lipschitz_wCenter.continuous

/-- W-holomorphic disk laws, tested on all analytic disks landing in the set.
No open-set requirement. -/
structure WHolo (f : ℂ → X) (s : Set ℂ) : Prop where
  continuousOn : ContinuousOn f s
  center (φ : ℂ → ℂ)
    (hφ : ContinuousOn φ (closedBall 0 1) ∧ DifferentiableOn ℂ φ (ball 0 1))
    (hs : Set.MapsTo φ (closedBall 0 1) s)
    (u : C(Circle, X)) (hu : ∀ z : Circle, u z = f (φ z)) : wCenter u = f (φ 0)

/-- Disk extension principle. -/
class DiskSpace (X : Type*) [MetricSpace X] [WSpace X] : Prop where
  extend (u : C(Circle, X)) :
    ∃ f : ℂ → X, WHolo f (closedBall 0 1) ∧ ∀ z : Circle, f z = u z

end OAI.NumberTheory.Transcendence.Schanuel.CAT
end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta
section

/-!
# The q-Pochhammer product and theta functions

Foundation for the theta-function approach here to elliptic functions,
quasi periods, and q-expansions.

We calculate log derivatives by simple recurrences. This is particularly
suited to q-expansions: holomorphy in both arguments together with a
finite number of recurrence steps determines any expansion through finite
order. For instance we do not need to produce power series in two variables
explicitly.

One of these derivatives evaluated on the diagonal is a Lambert series.

Our odd theta function is normalized to derivative one at zero. Its
log derivative `L` is the primitive of −℘−G₂; our proof also yields
q-series formulas for ℘ and ℘', and proves joint holomorphy.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open Filter Topology

section Joint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {x : F} {f : ℂ → ℂ → ℂ} {q a : ℂ}

/-- Jointly holomorphic near a given point. -/
def Joint (f : ℂ → ℂ → ℂ) (q a : ℂ) : Prop :=
  AnalyticAt ℂ (fun p => f p.1 p.2) (q,a)

lemma Joint.comp {g h : F → ℂ} (hf : Joint f (g x) (h x))
    (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) :
    AnalyticAt ℂ (fun t => f (g t) (h t)) x :=
  AnalyticAt.comp (f := fun t => (g t, h t)) hf (hg.prod hh)

lemma Joint.slice (hf : Joint f q a) : AnalyticAt ℂ (f q) a :=
  hf.comp (g := fun _ => q) (h := id) analyticAt_const analyticAt_id

lemma Joint.deriv (hf : Joint f q a) : Joint (fun t => deriv (f t)) q a := by
  let ev : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ _ (0,1)
  unfold Joint at *
  refine ((ev.analyticAt _).comp hf.fderiv).congr ?_
  filter_upwards [hf.eventually_analyticAt] with p hp
  rcases p with ⟨y,z⟩
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z y).prodMk (hasDerivAt_id z))).deriv.symm

lemma Joint.transp (hf : Joint f q a) : Joint (Function.swap f) a q :=
  Joint.comp (g := Prod.snd) (h := Prod.fst) (x := (a,q)) hf analyticAt_snd analyticAt_fst

lemma Joint.ana (hf : Joint f q a) : AnalyticAt ℂ (fun p => f p.1 p.2) (q,a) := hf

end Joint

namespace Poch

def P (q a : ℂ) : ℂ := ∏' n : ℕ, (1 - a * q^n)

variable {q a : ℂ}

lemma P_joint (hq : ‖q‖ < 1) (a) : Joint P q a := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  obtain ⟨C,hC⟩ := exists_gt ‖a‖
  let K := {p : ℂ × ℂ | ‖p.1‖ < r} ∩ {p | ‖p.2‖ < C}
  have ho : IsOpen K :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)
  have h : HasProdLocallyUniformlyOn (fun n : ℕ => fun p : ℂ × ℂ => 1 + -(p.2 * p.1^n))
      (fun p => P p.1 p.2) K := by
    refine ((summable_geometric_of_lt_one ((norm_nonneg q).trans hr.le)
      hr').mul_left C).hasProdLocallyUniformlyOn_nat_one_add ho
        (.of_forall fun n p hp => ?_) (by fun_prop)
    rcases hp with ⟨hp,hp'⟩
    change ‖p.1‖ < r at hp
    change ‖p.2‖ < C at hp'
    rw [norm_neg, norm_mul, norm_pow]
    have := (norm_nonneg a).trans hC.le
    gcongr
  exact Analytic.analyticOnNhd_of_limit h (.of_forall (fun s => by
    dsimp
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact DifferentiableOn.mul (by fun_prop) ih)) ho _ ⟨hr,hC⟩

lemma P_prod (hq : ‖q‖ < 1) (a) : HasProd (fun n : ℕ => 1 - a*q^n) (P q a) :=
  (multipliable_one_add_of_summable
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)).hasProd

lemma P_rec (hq : ‖q‖ < 1) (a) : P q a = (1-a) * P q (a*q) := by
  have tail : HasProd (fun n : ℕ => 1 - a*q^(n+1)) (P q (a*q)) := by
    simpa only [pow_succ', mul_assoc] using P_prod hq (a*q)
  refine (P_prod hq a).unique ?_
  simpa using HasProd.zero_mul (f := fun n => 1-a*q^n) tail


lemma P_ne (hq : ‖q‖ < 1) (h : ∀ n : ℕ, a*q^n ≠ 1) : P q a ≠ 0 := by
  unfold P
  simp_rw [sub_eq_add_neg]
  exact tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(a*q^n))
    (fun n => by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (h n).symm)
    (((summable_geometric_of_norm_lt_one hq).mul_left a).neg.norm)



lemma unit_ne (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) : P q a ≠ 0 := by
  refine P_ne hq fun n => ne_of_apply_ne norm ?_
  rw [norm_mul, norm_pow, norm_one]
  exact ((mul_le_of_le_one_right (norm_nonneg a) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt ha).ne

@[simp] lemma P_zero (q) : P q 0 = 1 := by simp [P]

lemma zero_P (a) : P 0 a = 1-a := by rw [P_rec (by simp)]; simp

def H (q a : ℂ) : ℂ := -a * deriv (P q) a / P q a
def R (q a : ℂ) : ℂ := a * deriv (H q) a
def S (q a : ℂ) : ℂ := a * deriv (R q) a

def r (a : ℂ) : ℂ := a / (1-a)^2
def s (a : ℂ) : ℂ := a*(1+a) / (1-a)^3

lemma H_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint H q a :=
  (analyticAt_snd.neg.mul (P_joint hq _).deriv.ana).div (P_joint hq _).ana ha

lemma R_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint R q a :=
  analyticAt_snd.mul (H_joint hq ha).deriv.ana

lemma S_joint (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : Joint S q a :=
  analyticAt_snd.mul (R_joint hq ha).deriv.ana

@[simp] lemma R_zero (q) : R q 0 = 0 := zero_mul _
@[simp] lemma S_zero (q) : S q 0 = 0 := zero_mul _

lemma ne_next (hq : ‖q‖ < 1) (ha : P q a ≠ 0) :
    1-a ≠ 0 ∧ P q (a*q) ≠ 0 := by
  rw [P_rec hq] at ha
  exact mul_ne_zero_iff.mp ha

private lemma step {f : ℂ → ℂ} (h : AnalyticAt ℂ f (a*q)) :
    HasDerivAt (fun x => f (x*q)) (deriv f (a*q)*q) a :=
  h.differentiableAt.hasDerivAt.comp (h := fun x => x*q) a
    (by simpa using (hasDerivAt_id' a).mul_const q)

lemma H_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : H q a = a / (1-a) + H q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).const_sub 1).mul (step (P_joint hq (a*q)).slice))
  rw [H, H, (d.congr_of_eventuallyEq (.of_forall (P_rec hq))).deriv, P_rec hq a]
  field_simp
  ring

lemma R_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : R q a = r a + R q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div ((hasDerivAt_id' a).const_sub 1) hna).add
    (step (H_joint hq hn).slice))
  have e : H q =ᶠ[𝓝 a] fun t => t / (1-t) + H q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => H_rec hq)
  rw [R, R, r, (d.congr_of_eventuallyEq e).deriv]
  ring

lemma S_rec (hq : ‖q‖ < 1) (ha : P q a ≠ 0) : S q a = s a + S q (a*q) := by
  obtain ⟨hna,hn⟩ := ne_next hq ha
  have d := (((hasDerivAt_id' a).div (((hasDerivAt_id' a).const_sub 1).pow 2)
    (pow_ne_zero _ hna)).add (step (R_joint hq hn).slice))
  have e : R q =ᶠ[𝓝 a] fun t => r t + R q (t*q) :=
    ((P_joint hq a).slice.continuousAt.eventually_ne ha).mono (fun _ => R_rec hq)
  rw [S, S, s, (d.congr_of_eventuallyEq e).deriv]
  norm_num
  field_simp
  ring

lemma r_double (ha : 1-a ≠ 0) (hb : 1+a ≠ 0) : r a + r (-a) = 4 * r (a^2) := by
  unfold r
  rw [sub_neg_eq_add, show 1-a^2 = (1-a)*(1+a) by ring]
  field_simp
  ring

lemma R_zero_q (ha : 1-a ≠ 0) : R 0 a = r a := by
  rw [R_rec (by simp) (by rwa [zero_P]), mul_zero, R_zero, add_zero]

lemma S_zero_q (ha : 1-a ≠ 0) : S 0 a = s a := by
  rw [S_rec (by simp) (by rwa [zero_P]), mul_zero, S_zero, add_zero]

open EisensteinSeries
open scoped ArithmeticFunction.sigma

lemma r_tsum (ha : ‖a‖ < 1) : ∑' c : ℕ+, ((c:ℕ):ℂ) * a^(c:ℕ) = r a := by
  rw [r, ← tsum_coe_mul_geometric_of_norm_lt_one ha,
    tsum_pnat_eq_tsum_succ (f := fun c => ((c:ℕ):ℂ) * a^c),
    (hasSum_coe_mul_geometric_of_norm_lt_one ha).summable.tsum_eq_zero_add]
  simp

/-- The diagonal value. -/
lemma R_diag (hq : ‖q‖ < 1) :
    R q q = ∑' n : ℕ+, ((σ 1 (n:ℕ):ℕ):ℂ) * q^(n:ℕ) := by
  let g (n : ℕ) := ∑' c : ℕ+, ((c:ℕ):ℂ)^1 * q^(n*(c:ℕ))
  let f (n : ℕ) := R q (q^(n+1))
  have hs : Summable (fun n => g (n+1)) :=
    summable_pnat_iff_summable_succ.mp (summable_prod_mul_pow 1 hq).prod
  have hg n : g (n+1) = f n - f (n+1) := by
    have hn : ‖q^(n+1)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
    simp only [g, pow_one, pow_mul, f]
    rw [r_tsum hn, R_rec hq (unit_ne hq hn), ← pow_succ, add_sub_cancel_right]
  have hf : Tendsto f atTop (𝓝 0) := by
    rw [← R_zero q]
    exact (R_joint hq (by simp)).slice.continuousAt.tendsto.comp
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1))
  rw [← tsum_prod_pow_eq_tsum_sigma 1 hq]
  change R q q = ∑' n : ℕ+, g n
  rw [tsum_pnat_eq_tsum_succ]
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  simp_rw [hg, Finset.sum_range_sub']
  rw [show R q q = f 0 - 0 by simp [f]]
  exact tendsto_const_nhds.sub hf

end Poch

/-! ### Theta -/

open UpperHalfPlane Poch

/-- Odd theta function, derivative one. -/
def theta (t z : ℂ) :=
  ex (-(z/2)) * P (ex t) (ex z) * P (ex t) (ex (t-z)) / (-(tatePeriod) * P (ex t) (ex t)^2)

variable {τ : ℍ} {z : ℂ}

lemma P_diagne (τ : ℍ) : P (ex τ) (ex τ) ≠ 0 :=
  unit_ne (ex_lt τ) (ex_lt τ)

lemma theta_den (τ : ℍ) : -(tatePeriod) * P (ex τ) (ex τ)^2 ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr tatePeriod_ne_zero) (pow_ne_zero _ (P_diagne τ))

lemma anaP {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : F} {g h : F → ℂ} (hg : AnalyticAt ℂ g x) (hh : AnalyticAt ℂ h x) (hn : ‖g x‖ < 1) :
    AnalyticAt ℂ (fun t => P (g t) (h t)) x :=
  (P_joint hn _).comp hg hh
set_option maxHeartbeats 800000 in
lemma joint_theta (τ : ℍ) (z) : Joint theta τ z := by
  unfold Joint theta
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) ((τ:ℂ),z) := (ex_ana _).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2/2))) ((τ:ℂ),z) :=
    (ex_ana _).comp (analyticAt_snd.div_const (c := (2 : ℂ))).neg
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1-p.2)) ((τ:ℂ),z) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.2) ((τ:ℂ),z) := (ex_ana _).comp analyticAt_snd
  have h5 : AnalyticAt ℂ (fun _ : ℂ × ℂ => -tatePeriod) ((τ:ℂ),z) := analyticAt_const
  have h6 := (h2.mul (anaP h1 h4 (ex_lt τ))).mul (anaP h1 h3 (ex_lt τ))
  exact h6.div (h5.mul ((anaP h1 h1 (ex_lt τ)).pow 2)) (theta_den τ)





private lemma theta_odd_exp (τ : ℍ) (z : ℂ) : theta τ z =
    (ex (-(z/2)) - ex (z/2)) * (P (ex τ) (ex (τ+z)) * P (ex τ) (ex (τ-z))) /
      (-(tatePeriod) * P (ex τ) (ex τ)^2) := by
  rw [theta, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add,
    ← mul_assoc, mul_one_sub, ← ex_add, show -(z/2)+z = z/2 by ring, mul_assoc]

lemma theta_neg (τ : ℍ) (z) : theta τ (-z) = -theta τ z := by
  rw [theta_odd_exp τ (-z), theta_odd_exp τ z, neg_div, neg_neg, sub_neg_eq_add,
    ← sub_eq_add_neg]
  ring

lemma theta_zero (τ : ℍ) : theta τ 0 = 0 := by rw [theta_odd_exp]; simp

lemma theta_one (τ : ℍ) (z) : theta τ (z+1) = -theta τ z := by
  rw [theta, theta, ← sub_sub, ex_sub _ 1, ex_one, div_one, ex_add, ex_one, mul_one, add_div, neg_add, ex_add, ex_neg (1/2), ex_half]

  ring

lemma theta_tau (τ : ℍ) (z) :
    theta τ (z+τ) = -ex (-(τ/2) - z) * theta τ z := by
  rw [neg_mul, ← mul_neg, ← theta_neg]
  unfold theta
  rw [show (τ:ℂ)-(z+τ) = -z by ring, sub_neg_eq_add, add_comm (τ:ℂ) z,
    show -((z+τ)/2) = (-(τ/2) - z) + -(-z/2) by ring, ex_add]
  ring

lemma P_nonzero (h : z ∉ lat τ) : P (ex τ) (ex z) ≠ 0 := by
  refine P_ne (ex_lt τ) fun n e => h ?_
  rw [← ex_nat, ← ex_add, ex_eq_one] at e
  obtain ⟨m,e⟩ := e
  refine mem_lat.mpr ⟨-(n:ℤ), m, ?_⟩
  push_cast
  rw [← e]
  ring

lemma reflected_off (h : z ∉ lat τ) : (τ:ℂ)-z ∉ lat τ := by
  intro e
  exact h (by simpa using (lat τ).sub_mem (tau_mem τ) e)

lemma theta_ne (h : z ∉ lat τ) : theta τ z ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (ex_ne _) (P_nonzero h))
    (P_nonzero (reflected_off h))) (theta_den τ)

lemma theta_zero_iff (τ : ℍ) (z) : theta τ z = 0 ↔ z ∈ lat τ := by
  refine ⟨fun h => by_contradiction fun hz => theta_ne hz h, fun hz => ?_⟩
  let f := fun z => theta τ z = 0
  have h₁ : Function.Periodic f 1 := fun w => propext (by simp [f,theta_one])
  have hτ : Function.Periodic f τ := fun w => propext (by simp [f,theta_tau])
  obtain ⟨a,b,rfl⟩ := mem_lat.mp hz
  simpa [f] using Eq.mpr (((hτ.zsmul a).add_period (h₁.zsmul b)) 0) (theta_zero τ)

/-- Theta divided by z, regularized. -/
def thetaUnit (t z : ℂ) :=
  ex (-(z/2)) * dslope ex 0 z * P (ex t) (ex (t+z)) * P (ex t) (ex (t-z)) /
    ((tatePeriod) * P (ex t) (ex t)^2)

lemma theta_factor (τ : ℍ) (z) : theta τ z = z * thetaUnit τ z := by
  rw [theta, thetaUnit, P_rec (ex_lt τ) (ex z), mul_comm (ex z), ← ex_add, neg_mul, div_neg]
  have e := sub_smul_dslope ex 0 z
  rw [sub_zero, smul_eq_mul, ex_zero] at e
  rw [← neg_sub, ← e]
  ring

lemma thetaUnit_zero (τ : ℍ) : thetaUnit τ 0 = 1 := by
  have := P_diagne τ
  simp [thetaUnit, (ex_deriv 0).deriv]
  field_simp

lemma ana_dslope {f : ℂ → ℂ} (h : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f z) z :=
  let ⟨_,hp⟩ := h; ⟨_,hp.has_fpower_series_dslope_fslope⟩
set_option maxHeartbeats 800000 in
lemma joint_thetaUnit (τ : ℍ) : Joint thetaUnit τ 0 := by
  have : AnalyticAt ℂ (fun p : ℂ × ℂ => dslope ex 0 p.2) (τ,0) :=
    (ana_dslope (ex_ana _)).comp (f := Prod.snd) (x := ((τ:ℂ),0)) analyticAt_snd
  unfold Joint thetaUnit
  have h1 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) ((τ:ℂ),0) := (ex_ana _).comp analyticAt_fst
  have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (-(p.2/2))) ((τ:ℂ),0) :=
    (ex_ana _).comp (analyticAt_snd.div_const (c := (2 : ℂ))).neg
  have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1-p.2)) ((τ:ℂ),0) :=
    (ex_ana _).comp (analyticAt_fst.sub analyticAt_snd)
  have h4 : AnalyticAt ℂ (fun p : ℂ × ℂ => ex (p.1 + p.2)) ((τ:ℂ),0) :=
    (ex_ana _).comp (analyticAt_fst.add analyticAt_snd)
  have h5 : AnalyticAt ℂ (fun _ : ℂ × ℂ => tatePeriod) ((τ:ℂ),0) := analyticAt_const
  have h6 := ((h2.mul this).mul (anaP h1 h4 (ex_lt τ))).mul (anaP h1 h3 (ex_lt τ))
  exact h6.div (h5.mul ((anaP h1 h1 (ex_lt τ)).pow 2))
    (mul_ne_zero tatePeriod_ne_zero (pow_ne_zero _ (P_diagne τ)))






lemma deriv_theta_zero (τ : ℍ) : HasDerivAt (theta τ) 1 0 := by
  rw [show theta τ = _ from funext (theta_factor τ)]
  simpa [thetaUnit_zero] using!
    (hasDerivAt_id' (0 : ℂ)).mul (joint_thetaUnit τ).slice.differentiableAt.hasDerivAt

/-- Log derivative L in variable z. -/
def L (t z : ℂ) := deriv (theta t) z / theta t z

lemma L_joint (h : z ∉ lat τ) : Joint L τ z :=
  (joint_theta τ z).deriv.ana.div (joint_theta τ z).ana (theta_ne h)

lemma deriv_theta (h : z ∉ lat τ) :
    HasDerivAt (theta τ) (L τ z * theta τ z) z := by
  rw [L, div_mul_cancel₀ _ (theta_ne h)]
  exact (joint_theta τ z).slice.differentiableAt.hasDerivAt

lemma off_add (h : z ∉ lat τ) {w} (hw : w ∈ lat τ) : z+w ∉ lat τ :=
  fun e => h (by simpa using (lat τ).sub_mem e hw)

lemma off_neg (h : z ∉ lat τ) : -z ∉ lat τ := by simpa

lemma L_one (h : z ∉ lat τ) : L τ (z+1) = L τ z := by
  have d₁ := (deriv_theta (off_add h (one_lat τ))).comp_add_const z 1
  have e := d₁.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_one τ)))
  rw [theta_one, mul_neg, neg_inj] at e
  exact mul_right_cancel₀ (theta_ne h) e

lemma L_tau (h : z ∉ lat τ) : L τ (z+τ) = L τ z - (tatePeriod) := by
  have d₁ := (deriv_theta (off_add h (tau_mem τ))).comp_add_const z τ
  have d₂ := ((ex_deriv _).comp z ((hasDerivAt_id' z).const_sub (-((τ:ℂ)/2)))).neg.mul
    (deriv_theta h)
  have e := d₁.unique (d₂.congr_of_eventuallyEq (.of_forall (theta_tau τ)))
  apply mul_right_cancel₀ (theta_ne (off_add h (tau_mem τ)))
  rw [e, theta_tau]
  simp only [Function.comp_apply, Pi.neg_apply]
  ring

lemma L_neg (h : z ∉ lat τ) : L τ (-z) = - L τ z := by
  have d := (deriv_theta (off_neg h)).comp (h := Neg.neg) z (hasDerivAt_id' z).neg
  have e := d.unique ((deriv_theta h).neg.congr_of_eventuallyEq (.of_forall (theta_neg τ)))
  apply mul_right_cancel₀ (theta_ne h)
  rwa [theta_neg, mul_neg_one, mul_neg, neg_neg, ← neg_mul] at e

/-- Regularization at zero. -/
def L0 (t z : ℂ) := deriv (thetaUnit t) z / thetaUnit t z

lemma L0_joint (τ : ℍ) : Joint L0 τ 0 :=
  (joint_thetaUnit τ).deriv.ana.div (joint_thetaUnit τ).ana (by simp [thetaUnit_zero])

lemma L_regular (h : z ∉ lat τ) : L τ z = 1/z + L0 τ z := by
  have hne := theta_ne h
  rw [theta_factor] at hne
  obtain ⟨hz,hu⟩ := mul_ne_zero_iff.mp hne
  have d : DifferentiableAt ℂ (thetaUnit τ) z := by
    refine ((joint_theta τ z).slice.differentiableAt.div differentiableAt_id hz).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hz] with t ht
    exact ((div_eq_iff ht).mpr (by rw [theta_factor, mul_comm])).symm
  have e := (deriv_theta h).unique (((hasDerivAt_id' z).mul d.hasDerivAt).congr_of_eventuallyEq
    (.of_forall (theta_factor τ)))
  rw [theta_factor] at e
  unfold L0
  field_simp
  linear_combination e

lemma L0_zero (τ : ℍ) : L0 τ 0 = 0 := by
  have he : (fun z => L0 τ (-z)) =ᶠ[𝓝[≠] 0] fun z => - L0 τ z := by
    filter_upwards [punct_off (stdPair τ) 0] with z hz
    have h := L_neg hz
    rw [L_regular (off_neg hz), L_regular hz, div_neg] at h
    linear_combination h
  have hc := (L0_joint τ).slice.continuousAt
  have hg : ContinuousAt (fun z => L0 τ (-z)) 0 :=
    ContinuousAt.comp (g := L0 τ) (f := Neg.neg) (by simpa) (by fun_prop)
  have e := (fill_apply hg).symm.trans (fill_of_eq hc.neg he)
  simpa [CharZero.eq_neg_self_iff] using e

lemma L0_ana (h : z ∉ lat τ) : AnalyticAt ℂ (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  refine ((L_joint h).slice.sub ((analyticAt_const (v := (1 : ℂ))).div analyticAt_id hz)).congr ?_
  filter_upwards [off_lat h] with x hx
  exact sub_eq_iff_eq_add'.mpr (L_regular hx)

lemma deriv_L_reg (h : z ∉ lat τ) :
    deriv (L τ) z = - (1/z^2) + deriv (L0 τ) z := by
  have hz : z ≠ 0 := fun e => h (e ▸ (lat τ).zero_mem)
  have d := (((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id' z) hz).add
    (L0_ana h).differentiableAt.hasDerivAt)
  simpa [div_eq_mul_inv] using (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_regular)).deriv

open PeriodPair

/-- The defect of L as primitive of −℘. We identify it with G₂ below. -/
def eta (t : ℂ) := - deriv (L0 t) 0

lemma deriv_L_defect (hz : z ∉ lat τ) :
    -deriv (L τ) z - ℘[stdPair τ] z = eta τ := by
  let f x := -deriv (L τ) x - ℘[stdPair τ] x
  have hd x (hx : x ∉ lat τ) := (L_joint hx).slice.differentiableAt.hasDerivAt
  have hp w c (hw : w ∈ lat τ)
      (he : ∀ x, x ∉ lat τ → L τ (x+w) = L τ x - c) :
      Per f w := by
    intro y
    filter_upwards [punct_off (stdPair τ) y] with x hx
    have e := ((hd _ (off_add hx hw)).comp_add_const x w).unique
      (((hd x hx).sub_const c).congr_of_eventuallyEq ((off_lat hx).mono he))
    simp [f,e, per_X hw x]
  have hτ := hp τ (tatePeriod) (tau_mem τ) fun _ => L_tau
  have h1 := hp 1 0 (one_lat τ) fun _ h => by rw [sub_zero, L_one h]
  have ha x (hx : x ∉ lat τ) : AnalyticAt ℂ f x :=
    (L_joint hx).slice.deriv.neg.sub (ana_X hx)
  let g x := -deriv (L0 τ) x - (stdPair τ).weierstrassPExcept 0 x
  have hg : AnalyticAt ℂ g 0 :=
    (L0_joint τ).slice.deriv.neg.sub ((stdPair τ).analyticAt_weierstrassPExcept _)
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [punct_off (stdPair τ) 0] with x hx
    dsimp only [f,g]
    rw [deriv_L_reg hx, expand_X]
    ring
  have e := elliptic_const (stdPair τ) hτ h1 (ext_lattice (L:=stdPair τ) hτ h1
    ⟨_,hg,he⟩ (fun x hx => .analytic (ha x hx))) z 0
  rw [fill_apply (ha z hz).continuousAt, fill_of_eq hg.continuousAt he] at e
  simpa only [f,g, eta, weierstrassPExcept_zero, sub_zero] using e

private lemma dP (h : z ∉ lat τ) : HasDerivAt (fun w => P (ex τ) (ex w))
    (-(tatePeriod) * H (ex τ) (ex z) * P (ex τ) (ex z)) z := by
  convert! ((P_joint (ex_lt τ) (ex z)).slice.differentiableAt.hasDerivAt.comp
    (h := ex) z (ex_deriv z)) using 1
  unfold H
  have := P_nonzero h
  field_simp

lemma L_formula (h : z ∉ lat τ) :
    L τ z = (tatePeriod) * (-1/2 - H (ex τ) (ex z) + H (ex τ) (ex (τ-z))) := by
  have d := ((((ex_deriv _).comp z ((hasDerivAt_id' z).div_const 2).neg).mul (dP h)).mul
    ((dP (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).div_const
      (-(tatePeriod) * P (ex τ) (ex τ)^2)
  apply mul_right_cancel₀ (theta_ne h)
  rw [(deriv_theta h).unique d]
  simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, theta]
  ring

private lemma dH (h : z ∉ lat τ) :
    HasDerivAt (fun w => H (ex τ) (ex w)) ((tatePeriod) * R (ex τ) (ex z)) z := by
  convert! (((H_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold R; ring

lemma X_formula (h : z ∉ lat τ) : ℘[stdPair τ] z =
    (tatePeriod)^2 * (R (ex τ) (ex z) + R (ex τ) (ex (τ-z))) - eta τ := by
  have d := (((dH h).const_sub (-1/2)).add
    ((dH (reflected_off h)).comp z ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul (tatePeriod)
  have d' := (d.congr_of_eventuallyEq
    (show L τ =ᶠ[𝓝 z] _ from (off_lat h).mono fun _ => L_formula)).deriv
  rw [← deriv_L_defect h, d']
  ring

private lemma dR (h : z ∉ lat τ) :
    HasDerivAt (fun w => R (ex τ) (ex w)) ((tatePeriod) * S (ex τ) (ex z)) z := by
  convert! (((R_joint (ex_lt τ) (P_nonzero h)).slice.differentiableAt.hasDerivAt).comp
    (h := ex) z (ex_deriv z)) using 1
  unfold S; ring

lemma Y_formula (h : z ∉ lat τ) : ℘'[stdPair τ] z =
    (tatePeriod)^3 * (S (ex τ) (ex z) - S (ex τ) (ex (τ-z))) := by
  have d := (((dR h).add ((dR (reflected_off h)).comp z
    ((hasDerivAt_id' z).const_sub (τ:ℂ)))).const_mul ((tatePeriod)^2)).sub_const (eta τ)
  rw [(deriv_X h).unique (d.congr_of_eventuallyEq ((off_lat h).mono fun _ => X_formula))]
  ring

lemma eta_diag (τ : ℍ) : eta τ = (tatePeriod)^2 * (-1/12 + 2 * R (ex τ) (ex τ)) := by
  -- The regular part of ω² r(ex z) at zero. It exists by X_formula.
  let f z := (stdPair τ).weierstrassPExcept 0 z + eta τ -
    (tatePeriod)^2 * (R (ex τ) (ex (z+τ)) + R (ex τ) (ex (τ-z)))
  have hc : ContinuousAt f 0 := by
    have hR (g : ℂ → ℂ) (hg : ContinuousAt g 0) (he : g 0 = τ) :
        ContinuousAt (fun t => R (ex τ) (ex (g t))) 0 :=
      ContinuousAt.comp (g := R (ex τ)) (f := fun t => ex (g t))
        (by simpa [he] using (R_joint (ex_lt τ) (P_diagne τ)).slice.continuousAt)
        ((ex_ana _).continuousAt.comp hg)
    exact (((stdPair τ).analyticAt_weierstrassPExcept 0).continuousAt.add
      continuousAt_const).sub (continuousAt_const.mul
        ((hR _ (by fun_prop) (by simp)).add (hR _ (by fun_prop) (by simp))))
  have hf z (h : z ∉ lat τ) : f z = (tatePeriod)^2 * r (ex z) - 1/z^2 := by
    dsimp [f]
    have e := X_formula h
    rw [expand_X, R_rec (ex_lt τ) (P_nonzero h), ← ex_add] at e
    linear_combination e
  -- Compute by duplication.
  have hd : ContinuousAt (fun z => r (-ex z)) 0 := by
    have := (ex_ana 0).continuousAt
    unfold r
    fun_prop (disch := norm_num)
  have hd₂ := punct_inj (f := (2*·)) (x := 0) (by fun_prop)
    (mul_right_injective₀ (by norm_num))
  have hn : ∀ᶠ z in 𝓝[≠] 0, 1 + ex z ≠ 0 :=
    (((ex_ana 0).continuousAt.const_add 1).eventually_ne (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have e : (fun z => f z + (tatePeriod)^2*r (-ex z)) =ᶠ[𝓝[≠] 0] fun z => 4*f (2*z) := by
    filter_upwards [punct_off (stdPair τ) 0, hn,
      hd₂.eventually (punct_off (stdPair τ) _)] with z h hne h2
    rw [hf z h, hf _ h2, two_mul z, ex_add, ← sq, ← two_mul z, mul_pow]
    have ha := (ne_next (ex_lt τ) (P_nonzero h)).1
    linear_combination (tatePeriod)^2 * r_double ha hne
  have hj : ContinuousAt (fun z => f (2*z)) 0 := ContinuousAt.comp
    (g := f) (f := (2*·)) (by simpa) (by fun_prop)
  have v := (fill_apply (hc.add (hd.const_mul ((tatePeriod)^2)))).symm.trans
    (fill_of_eq (hj.const_mul 4) e)
  norm_num [f, r] at v
  linear_combination -v/3

open EisensteinSeries

lemma eta_E2 (τ : ℍ) : eta τ = -((tatePeriod)^2) * E2 τ / 12 := by
  rw [eta_diag, R_diag (ex_lt τ), E2_eq_tsum_cexp, ex, tatePeriod]
  ring

lemma eta_G2 (τ : ℍ) : eta τ = G2 τ := by
  rw [eta_diag, R_diag (ex_lt τ), G2_eq_tsum_cexp, riemannZeta_two, tate_sq, ex, tatePeriod]
  ring

lemma ana_eta (τ : ℍ) : AnalyticAt ℂ eta (τ:ℂ) :=
  ((L0_joint τ).deriv.transp.slice).neg

/-! ### Joint holomorphy of ℘ -/

lemma nearby_tau (τ : ℍ) : ∀ᶠ t : ℂ in 𝓝 (τ:ℂ), ∃ τ' : ℍ, t = τ' :=
  (eventually_mem_set.mpr
    (isOpen_upperHalfPlaneSet.mem_nhds τ.2)).mono fun t ht => ⟨⟨t,ht⟩, rfl⟩

lemma nearby_off (h : z ∉ lat τ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), z), ∃ t : ℍ, p.1 = t ∧ p.2 ∉ lat t := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_theta τ z).ana.continuousAt.eventually_ne (theta_ne h)]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  exact ⟨t, rfl, (theta_zero_iff _ _).not.mp he⟩

lemma nearby_lat (τ : ℍ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 ((τ:ℂ), 0), ∃ t : ℍ, p.1 = t ∧ (p.2 ∈ lat t → p.2 = 0) := by
  filter_upwards [continuousAt_fst.eventually (nearby_tau τ),
    (joint_thetaUnit τ).ana.continuousAt.eventually_ne (show _ ≠ 0 by simp [thetaUnit_zero])]
    with ⟨t,x⟩ ht he
  change ∃ t' : ℍ, t = t' at ht
  obtain ⟨t,rfl⟩ := ht
  refine ⟨t, rfl, fun h => ?_⟩
  have := (theta_zero_iff _ _).mpr h
  rw [theta_factor] at this
  exact (mul_eq_zero.mp this).resolve_right he

lemma X_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘[stdPair (ofComplex t)]) τ z := by
  refine ((L_joint h).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),z)) analyticAt_fst)).congr ?_
  filter_upwards [nearby_off h] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp [← deriv_L_defect hx]

lemma Y_joint (h : z ∉ lat τ) :
    Joint (fun t => ℘'[stdPair (ofComplex t)]) τ z := by
  simpa using (X_joint h).deriv

lemma X0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).weierstrassPExcept 0) τ 0 := by
  refine ((L0_joint τ).deriv.ana.neg.sub ((ana_eta τ).comp
    (f := Prod.fst) (x := ((τ:ℂ),(0:ℂ))) analyticAt_fst)).congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  by_cases h : x ∈ lat s
  · obtain rfl : x = 0 := hx h
    simp [eta]
  · have e := deriv_L_defect h
    rw [deriv_L_reg h, expand_X] at e
    simp
    linear_combination e

lemma Y0_joint (τ : ℍ) :
    Joint (fun t => (stdPair (ofComplex t)).derivWeierstrassPExcept 0) τ 0 := by
  refine (X0_joint τ).deriv.ana.congr ?_
  filter_upwards [nearby_lat τ] with ⟨t,x⟩ ht
  obtain ⟨s,e,hx⟩ := ht
  change t = s at e
  subst t
  simp
  exact ((stdPair s).eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0)
    (fun h => h.2 (hx h.1))

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.Analysis.Harmonic.Disc
section

/-!
# Disc automorphisms; representation of Poisson by averaging after change of center

Automorphism facts adapted (extended to the closed disk) from private T in
`Curves.Localization.Uniformization`.
-/

section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

def discSwap (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

namespace discSwap

variable {a z : ℂ}

@[simp] theorem at_zero (a : ℂ) : discSwap a 0 = a := by simp [discSwap]
@[simp] theorem at_self (a : ℂ) : discSwap a a = 0 := by simp [discSwap]
@[simp] theorem zero (z : ℂ) : discSwap 0 z = -z := by simp [discSwap]

theorem denom (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    1 - conj a * z ≠ 0 := by
  have h : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)).trans_lt
      (mem_ball_zero_iff.mp ha)
  exact sub_ne_zero.mpr (fun e ↦ (show ‖(1:ℂ)‖ = 1 from norm_one).not_lt
    (by rwa [e]))

private theorem gap :
    ‖1 - conj a * z‖ ^ 2 - ‖a - z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_sub, map_one, map_mul,
    Complex.normSq_conj, starRingEnd_self_apply, one_mul]
  ring

theorem maps_ball (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (ball 0 1) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff, discSwap, norm_div,
    div_lt_one (norm_pos_iff.mpr (denom ha (ball_subset_closedBall hz)))]
  have hp {w : ℂ} (hw : w ∈ ball 0 1) : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    (sub_pos.mp (gap.symm ▸ mul_pos (hp ha) (hp hz)))

theorem maps_sphere (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (sphere 0 1) (sphere 0 1) := by
  intro z hz
  have hn := norm_ne_zero_iff.mpr (denom ha (sphere_subset_closedBall hz))
  rw [mem_sphere_zero_iff_norm, discSwap, norm_div, div_eq_one_iff_eq hn]
  have h := gap (a := a) (z := z)
  rw [mem_sphere_zero_iff_norm.mp hz, one_pow, sub_self, mul_zero, sub_eq_zero] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h.symm

theorem maps_closedBall (ha : a ∈ ball 0 1) :
    MapsTo (discSwap a) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · exact ball_subset_closedBall (maps_ball ha hz)
  · exact sphere_subset_closedBall (maps_sphere ha hz)

theorem twice (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    discSwap a (discSwap a z) = z := by
  rw [discSwap, div_eq_iff (denom ha (maps_closedBall ha hz))]
  have h : a - z = discSwap a z * (1 - conj a * z) := (div_eq_iff (denom ha hz)).mp rfl
  linear_combination h

theorem analytic (ha : a ∈ ball 0 1) :
    AnalyticOnNhd ℂ (discSwap a) (closedBall 0 1) := by
  intro z hz
  unfold discSwap
  fun_prop (disch := exact denom ha hz)
set_option maxHeartbeats 800000 in
theorem continuousOn :
    ContinuousOn (Function.uncurry discSwap) (ball 0 1 ×ˢ closedBall 0 1) := by
  have a : Continuous (fun p : ℂ × ℂ => p.1 - p.2) := continuous_fst.sub continuous_snd
  have b : Continuous (fun p : ℂ × ℂ => 1 - conj p.1 * p.2) :=
    continuous_const.sub ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
  exact a.continuousOn.div b.continuousOn (fun p hp ↦ denom hp.1 hp.2)




def circle (a : ℂ) (ha : a ∈ ball 0 1) : C(Circle, Circle) :=
  ⟨fun z ↦ ⟨discSwap a z, maps_sphere ha z.property⟩,
    ((analytic ha).continuousOn.comp_continuous (show Continuous (fun z : Circle ↦ (z:ℂ)) from continuous_subtype_val)
      (fun z ↦ sphere_subset_closedBall z.property)).subtype_mk _⟩

@[simp] theorem coe_circle (ha : a ∈ ball 0 1) (z : Circle) :
    ((circle a ha z : Circle) : ℂ) = discSwap a z := rfl

@[simp] theorem circle_twice (ha : a ∈ ball 0 1) (z : Circle) :
    circle a ha (circle a ha z) = z :=
  Subtype.ext (twice ha (sphere_subset_closedBall z.property))
set_option maxHeartbeats 800000 in
theorem continuous_circle : Continuous (fun a : ball (0 : ℂ) 1 ↦ circle a a.property) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  apply Continuous.subtype_mk
  have a : Continuous (fun p : ball (0 : ℂ) 1 × Circle ↦ ((p.1:ℂ), (p.2:ℂ))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have b := continuousOn.comp_continuous a (fun p ↦ ⟨p.1.property, sphere_subset_closedBall p.2.property⟩)
  exact b



end discSwap

/-- General change-of-center mean formula. -/
theorem poisson_eq_avg {f : ℂ → ℝ} {φ : ℂ → ℂ} {c c' : ℂ} {r r' : ℝ}
    (hr' : 0 < r') (hf : ContinuousOn f (sphere c r))
    (hφ : DiffContOnCl ℂ φ (ball c' r'))
    (hm : MapsTo φ (ball c' r') (ball c r))
    (hs : MapsTo φ (sphere c' r') (sphere c r)) :
    poisson f c r (φ c') = circleAverage (f ∘ φ) c' r' := by
  obtain ⟨G, hG, he⟩ := poisson.exists_real_part hf
  have ha : HarmonicContOnCl (poisson f c r ∘ φ) (ball c' r') := by
    constructor
    · intro z hz
      apply (harmonicAt_congr_nhds (f₂ := fun w ↦ (G (φ w)).re) ?_).mpr
      · exact (hG.comp (hφ.1.analyticOnNhd isOpen_ball) hm z hz).harmonicAt_re
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (he _ (hm hw)).symm
    · refine (poisson.continuousOn hf).comp hφ.2 (fun z hz ↦ ?_)
      rcases (mem_closedBall.mp (closure_ball_subset_closedBall hz)).lt_or_eq with hz | hz
      · exact ball_subset_closedBall (hm hz)
      · exact sphere_subset_closedBall (hs hz)
  refine (InnerProductSpace.HarmonicContOnCl.circleAverage_eq (R := r') (f := poisson f c r ∘ φ) (c := c')
    (by rwa [abs_of_pos hr'])).symm.trans ?_
  exact circleAverage_congr_sphere (by rw [abs_of_pos hr']; exact fun _ hz ↦ poisson.of_sphere (hs hz))

theorem poisson_eq_swap_avg {a : ℂ} (ha : a ∈ ball 0 1)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    poisson f 0 1 a = circleAverage (f ∘ discSwap a) 0 1 := by
  simpa only [discSwap.at_zero] using poisson_eq_avg zero_lt_one hf
    ⟨(discSwap.analytic ha).differentiableOn.mono ball_subset_closedBall,
      (discSwap.analytic ha).continuousOn.mono closure_ball_subset_closedBall⟩
    (discSwap.maps_ball ha) (discSwap.maps_sphere ha)

def discMove (a z : ℂ) : ℂ := discSwap a (-z)

namespace discMove

variable {a z : ℂ}

@[simp] theorem zero (z : ℂ) : discMove 0 z = z := by simp [discMove]

@[simp] theorem at_zero (a : ℂ) : discMove a 0 = a := by simp [discMove]

theorem maps_ball (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (ball 0 1) (ball 0 1) :=
  fun _ hz ↦ discSwap.maps_ball ha (by simpa using hz)

theorem maps_closedBall (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (closedBall 0 1) (closedBall 0 1) :=
  fun _ hz ↦ discSwap.maps_closedBall ha (by simpa using hz)

theorem maps_sphere (ha : a ∈ ball 0 1) :
    MapsTo (discMove a) (sphere 0 1) (sphere 0 1) :=
  fun _ hz ↦ discSwap.maps_sphere ha (by simpa using hz)

theorem analytic (ha : a ∈ ball 0 1) :
    AnalyticOnNhd ℂ (discMove a) (closedBall 0 1) :=
  (discSwap.analytic ha).comp analyticOnNhd_id.neg (fun _ hz ↦ by simpa using hz)

theorem diffContOnCl (ha : a ∈ ball 0 1) : DiffContOnCl ℂ (discMove a) (ball 0 1) :=
  ⟨(analytic ha).differentiableOn.mono ball_subset_closedBall,
    (analytic ha).continuousOn.mono closure_ball_subset_closedBall⟩

theorem inv (ha : a ∈ ball 0 1) (hz : z ∈ closedBall 0 1) :
    discMove (-a) (discMove a z) = z := by
  unfold discMove
  rw [show ∀ w, discSwap (-a) (-w) = -discSwap a w from fun w ↦ by
    unfold discSwap
    rw [show -a - -w = -(a - w) by ring, neg_div, map_neg, neg_mul_neg]]
  rw [discSwap.twice ha (by simpa using hz), neg_neg]

def circle (a : ℂ) (ha : a ∈ ball 0 1) : C(Circle, Circle) :=
  (discSwap.circle a ha).comp ⟨(fun z ↦ -z), by fun_prop⟩

@[simp] theorem coe_circle (ha : a ∈ ball 0 1) (z : Circle) :
    ((circle a ha z : Circle) : ℂ) = discMove a z := rfl

theorem continuous_circle : Continuous (fun a : ball (0 : ℂ) 1 ↦ circle a a.property) :=
  discSwap.continuous_circle.compCM continuous_const

end discMove

theorem poisson_eq_move_avg {a : ℂ} (ha : a ∈ ball 0 1)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    poisson f 0 1 a = circleAverage (f ∘ discMove a) 0 1 := by
  simpa only [discMove.at_zero] using poisson_eq_avg zero_lt_one hf
    (discMove.diffContOnCl ha) (discMove.maps_ball ha) (discMove.maps_sphere ha)

end OAI.Analysis.Harmonic

end
end
end

-- OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel

open MixedTate.Elliptic UpperHalfPlane Filter Topology
open scoped Classical

open ModularGroup MatrixGroups
open Poch

/-- Product of two Pochhammer tails. -/
def tails (q u : ℂ) : ℂ := P q u * P q (q / u)

/-- Integer exponents. -/
def A (c : ℕ) := (c^2 - 1) / 12

def B (c : ℕ) := (c^2 - c) / 2

/-- Smoothed theta product, with the sign fixed for exact distribution also at 2. -/
def smooth (c : ℕ) (q u : ℂ) :=
  q ^ A c / (-u)^B c * tails q u ^ (c^2) / tails q (u ^ c)

/-- Smoothing on the complex Tate curve. -/
def g (c : ℕ) (τ z : ℂ) := smooth c (ex τ) (ex z)

/-- Jacobi inversion for theta normalized at zero. -/
theorem theta_S (τ : ℍ) (z : ℂ) :
    theta (ModularGroup.S • τ : ℍ) (z / τ) =
      ex (z ^ 2 / (2*τ)) * theta τ z / τ := by
  set σ := ModularGroup.S • τ
  have hσ : (σ:ℂ) = -(τ:ℂ)⁻¹ := by rw [show σ = ModularGroup.S • τ from rfl, modular_S_smul]; exact inv_neg
  let a (w : ℂ) := w ^ 2 / (2*τ)
  let H (w : ℂ) := ((τ:ℂ) * theta σ (w / τ)) / (ex (a w) * theta τ w)
  have ht := τ.ne_zero
  have p1 : Per H 1 := by
    rw [← neg_neg (1:ℂ)]
    apply Per.neg
    apply Per.of_periodic
    intro w
    have e : theta τ (w + -1) = -theta τ w := by
      rw [← neg_neg (theta τ (w + -1)), ← theta_one]
      simp
    dsimp [H]
    rw [show (w + -1)/τ = w/τ + σ by rw [hσ]; ring, theta_tau, e,
      show a (w + -1) = (-((σ:ℂ)/2) - w/τ) + a w by dsimp [a]; rw [hσ]; ring, ex_add]
    rw [← mul_assoc, mul_comm (τ:ℂ), mul_assoc, mul_neg, mul_assoc, ← neg_mul]
    exact mul_div_mul_left _ _ (neg_ne_zero.mpr (ex_ne _))

  have p2 : Per H τ := by
    apply Per.of_periodic
    intro w
    dsimp [H]
    rw [add_div, div_self ht, theta_one, theta_tau]
    have e : a (w + τ) + (-((τ:ℂ)/2)-w) = a w := by
      dsimp [a]; field_simp; ring
    rw [← mul_assoc, mul_neg (ex _), ← ex_add, e]
    simp
  have aa (w) : AnalyticAt ℂ (fun v => ex (a v)) w :=
    (ex_ana _).comp (by dsimp [a]; fun_prop)
  let H0 (w : ℂ) := thetaUnit σ (w/τ) / (ex (a w) * thetaUnit τ w)
  have H0a : AnalyticAt ℂ H0 0 := by
    have : AnalyticAt ℂ (thetaUnit σ) ((0:ℂ)/τ) := by
      rw [zero_div]; exact (joint_thetaUnit σ).slice
    exact (this.comp (f := fun w : ℂ => w/τ) (by fun_prop)).div ((aa _).mul (joint_thetaUnit τ).slice)
      (by simp [thetaUnit_zero])
  have H0eq : H =ᶠ[𝓝[≠] 0] H0 := by
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp [H, H0]
    rw [theta_factor, theta_factor, ← mul_assoc, mul_div_cancel₀ _ ht,
      mul_left_comm (ex _), mul_div_mul_left _ _ hw]
  have Ha (w) (hw : w ∉ lat τ) : AnalyticAt ℂ H w :=
    (analyticAt_const.mul ((joint_theta _ _).slice.comp (by fun_prop))).div
      ((aa _).mul (joint_theta _ _).slice) (mul_ne_zero (ex_ne _) (theta_ne hw))
  have Hex := ext_lattice (L := stdPair τ) p2 p1 ⟨_, H0a, H0eq⟩
    (fun w hw => ExtHol.analytic (Ha w hw))
  by_cases hz : z ∈ lat τ
  · have e : z/τ ∈ lat σ := by
      have := std_scale ModularGroup.S τ
      rw [denom_S] at this
      exact (this.mem _).mp (by rwa [mul_div_cancel₀ _ ht])
    rw [(theta_zero_iff _ _).mpr hz, (theta_zero_iff _ _).mpr e]
    simp
  · have E : H z = 1 := by
      rw [← fill_apply (Ha z hz).continuousAt, elliptic_const (stdPair τ) p2 p1 Hex z 0,
        fill_of_eq H0a.continuousAt H0eq]
      simp [H0, thetaUnit_zero, a]
    rw [eq_div_iff ht, mul_comm]
    exact (div_eq_one_iff_eq (mul_ne_zero (ex_ne _) (theta_ne hz))).mp E

variable {c : ℕ}

lemma A_spec (hc : c.Coprime 6) : 12 * A c + 1 = c ^ 2 := by
  have hm : c ^ 2 % 12 = 1 := by
    rw [Nat.pow_mod]
    have he : (c % 12).Coprime 6 := by
      change Nat.gcd (c % 12) 6 = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd c (by decide : 6 ∣ 12),
        ← Nat.gcd_rec, Nat.gcd_comm]
      exact hc
    have hl := Nat.mod_lt c (by decide : 0 < 12)
    generalize (c % 12) = z at *
    revert he
    interval_cases z <;> decide
  unfold A; omega

lemma B_spec (c : ℕ) : 2 * B c + c = c ^ 2 := by
  have hm : c ^ 2 % 2 = c % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one c with h|h <;> simp [h]
  have : c ≤ c^2 := Nat.le_self_pow (by decide) _
  unfold B; omega

open ModularForm

private def Dfac (τ : ℍ) : ℂ := -(tatePeriod) * P (ex τ) (ex τ)^2

private theorem tails_ex (τ : ℍ) (z : ℂ) :
    tails (ex τ) (ex z) = Dfac τ * ex (z/2) * theta τ z := by
  unfold theta Dfac tails
  rw [ex_sub, ex_neg]
  have := P_diagne τ
  field_simp

private theorem discr (τ : ℍ) :
    ex τ * Dfac τ ^ 12 = (-(tatePeriod))^12 * discriminant τ := by
  suffices h : discriminant τ = ex τ * P (ex τ) (ex τ) ^ 24 by
    rw [h]; unfold Dfac; ring
  refine Eq.trans (discriminant_eq_q_prod τ) (congrArg₂ _ ?_ ?_)
  · simpa using (ex_q 1 τ).symm
  · have e := ((P_prod (ex_lt τ) (ex τ)).pow 24).tprod_eq
    rw [← e]
    refine tprod_congr fun i => ?_
    rw [eta_q_eq_pow, pow_succ' _ i]
    rfl

private theorem g_theta (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) :
    g c τ z =
      ((-(tatePeriod))^12 * discriminant τ) ^ A c / (-1)^B c *
        theta τ z ^ (c^2) / theta τ (c*z) := by
  have e : ex (z/2) ^ (c^2) = ex z ^ B c * ex (c*z/2) := by
    rw [← B_spec, ← ex_nat, ← ex_nat, ← ex_add]
    push_cast
    congr 1; ring
  have d : Dfac τ ^ (c^2) = (Dfac τ^12)^A c * Dfac τ := by
    rw [← A_spec hc, pow_succ, pow_mul]
  unfold g smooth
  rw [← ex_nat c z, tails_ex, tails_ex, ← discr, mul_pow (_ * _), mul_pow (Dfac _), e, d,
      show -(ex z) = -1 * ex z by ring, mul_pow (-1:ℂ), mul_pow (ex τ)]
  have : Dfac τ ≠ 0 := theta_den τ
  field_simp

theorem g_S (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) :
    g c (ModularGroup.S • τ : ℍ) (z/τ) = g c τ z := by
  have Δ : discriminant (ModularGroup.S • τ) = (τ:ℂ)^12 * discriminant τ := by
    have e := (slash_action_eq'_iff ..).mp (congrFun discriminant_S_invariant τ)
    rw [← denom_SL, denom_S] at e
    exact e
  rw [g_theta hc, g_theta hc, theta_S, show (c:ℂ)*(z/τ)=c*z/τ by ring, theta_S, Δ,
    mul_left_comm ((-(tatePeriod))^12), mul_pow, div_pow, mul_pow (ex _)]
  rw [← ex_nat, show (↑(c^2 : ℕ):ℂ) * (z^2 / (2*τ)) = (c*z)^2 / (2*τ) by push_cast; ring,
    ← A_spec hc, pow_succ (τ:ℂ) (12 * A c), pow_mul (τ:ℂ)]
  field_simp [τ.ne_zero]

lemma g_period_one (c : ℕ) (τ z : ℂ) : g c τ (z+1) = g c τ z := by
  simp [g, ex_add]

lemma g_period_tau (hc : c.Coprime 6) (τ : ℍ) (z : ℂ) : g c τ (z+τ) = g c τ z := by
  rw [← g_S hc, add_div, div_self τ.ne_zero, g_period_one, g_S hc]

theorem g_period (hc : c.Coprime 6) {τ : ℍ} {z w : ℂ} (e : z - w ∈ lat τ) :
    g c τ z = g c τ w := by
  have p : Function.Periodic (g c τ) (z - w) := by
    obtain ⟨a, b, h⟩ := mem_lat.mp e
    rw [← h]
    simpa using ((Function.Periodic.zsmul (g_period_tau hc τ) a).add_period
      (Function.Periodic.zsmul (g_period_one c τ) b))
  simpa using p w

theorem g_modular (hc : c.Coprime 6) (γ : SL(2, ℤ)) :
    ∀ (τ : ℍ) (z : ℂ), g c (γ • τ : ℍ) (z / denom γ τ) = g c τ z := by
  have cm (γ δ : SL(2, ℤ)) (τ : ℍ) : denom (γ*δ : SL(2, ℤ)) τ =
      denom δ τ * denom γ (δ • τ : ℍ) := by
    rw [map_mul, map_mul, denom_cocycle_σ, mul_comm]
    simp [UpperHalfPlane.σ]
  have one (τ : ℍ) : denom (1 : SL(2, ℤ)) τ = 1 := by rw [denom_SL]; simp
  have : γ ∈ Subgroup.closure {ModularGroup.S, T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction this using Subgroup.closure_induction with
  | mem γ h =>
    intro τ z
    rcases h with rfl|(_|_)
    · rw [denom_S, g_S hc]
    · rw [show denom T τ = 1 by rw [denom_SL]; simp [T], modular_T_smul]
      simp [g, ex_add]
  | one => intro τ z; rw [one_smul, one, div_one]

  | mul γ δ _ _ hg hd =>
    intro τ z
    rw [mul_smul, cm, ← div_div, hg, hd]
  | inv γ _ hg =>
    intro τ z
    rw [← hg, smul_inv_smul, div_div, ← cm, mul_inv_cancel, one, div_one]

theorem tails_ne {τ : ℍ} {z : ℂ} (h : z ∉ lat τ) : tails (ex τ) (ex z) ≠ 0 := by
  rw [tails_ex]
  exact mul_ne_zero (mul_ne_zero (theta_den _) (ex_ne _)) (theta_ne h)

theorem g_ne {τ : ℍ} {z : ℂ} (h : c*z ∉ lat τ) : g c τ z ≠ 0 := by
  have h' : z ∉ lat τ := fun hz => h (by simpa using (lat τ).smul_mem c hz)
  unfold g smooth
  rw [← ex_nat c z]
  simp [tails_ne h, tails_ne h']

lemma tails_joint {q u : ℂ} (hq : ‖q‖ < 1) (hu : u ≠ 0) : Joint tails q u :=
  (P_joint hq u).ana.mul ((P_joint hq _).comp analyticAt_fst
    (analyticAt_fst.div analyticAt_snd hu))

set_option maxHeartbeats 1200000 in
theorem g_joint {τ : ℍ} {z : ℂ} (h : c*z ∉ lat τ) : Joint (g c) τ z := by
  have he : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.1) ((τ:ℂ),z) := (ex_ana _).comp analyticAt_fst
  have hz : AnalyticAt ℂ (fun p : ℂ × ℂ => ex p.2) ((τ:ℂ),z) := (ex_ana _).comp analyticAt_snd
  have ht := (tails_joint (ex_lt τ) (ex_ne z)).comp he hz
  have hu := (tails_joint (ex_lt τ) (pow_ne_zero c (ex_ne z))).comp he (hz.pow c)
  have hn : tails (ex τ) ((ex z)^c) ≠ 0 := by simpa [← ex_nat] using tails_ne h
  exact (((he.pow (A c)).div (hz.neg.pow (B c)) (pow_ne_zero _ (neg_ne_zero.mpr (ex_ne z)))).mul
    (ht.pow (c^2))).div hu hn











/-! ### Distribution -/

variable {n : ℕ} {ζ : ℂ}

open Finset Polynomial

private lemma cdiff (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (a b : ℂ) :
    ∏ i ∈ range n, (a - ζ ^ i * b) = a ^ n - b ^ n := by
  simpa [eval_prod] using
    (congrArg (eval a) (X_pow_sub_C_eq_prod h (α := b) hn rfl).symm)

private lemma tails_dist (hn : 0 < n) (h : IsPrimitiveRoot ζ n)
    {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    ∏ i ∈ range n, tails q (ζ ^ i * u) = tails (q ^ n) (u ^ n) := by
  have d (ξ : ℂ) (hξ : IsPrimitiveRoot ξ n) (x : ℂ) :
      ∏ i ∈ range n, P q (ξ ^ i * x) = P (q ^ n) (x ^ n) := by
    have hq' : ‖q^n‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (by positivity) hq hn.ne'
    refine (hasProd_prod (s := range n) (fun i _ => P_prod hq (ξ ^ i * x))).unique ?_
    simp_rw [mul_assoc, cdiff hn hξ, one_pow, mul_pow, pow_right_comm q _ n]
    exact P_prod hq' _
  unfold tails
  have e (i : ℕ) : q/(ζ ^ i * u) = ζ⁻¹ ^ i * (q/u) := by
    rw [inv_pow]; simp only [div_eq_mul_inv, mul_inv]; ring
  simp_rw [prod_mul_distrib, e, d ζ h, d ζ⁻¹ h.inv, div_pow]

private lemma smooth_dist (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (cn : c.Coprime n)
    {q : ℂ} (hq : ‖q‖ < 1) (u : ℂ) :
    ∏ i ∈ range n, smooth c q (ζ ^ i * u) = smooth c (q ^ n) (u ^ n) := by
  have e : ∏ i ∈ range n, -(ζ ^ i * u) = -(u ^ n) := by
    simpa [hn.ne'] using cdiff hn h 0 u
  unfold smooth
  rw [prod_div_distrib, prod_mul_distrib, prod_div_distrib, prod_const, card_range, prod_pow, prod_pow,
    e, tails_dist hn h hq, pow_right_comm q _ n]
  simp_rw [mul_pow (_ ^ _) u, pow_right_comm ζ _ c]
  rw [tails_dist hn (h.pow_of_coprime c cn) hq, pow_right_comm u c]

private lemma hori (hn : 0 < n) (cn : c.Coprime n) (τ : ℍ) (z : ℂ) :
    ∏ i ∈ range n, g c τ ((i+z)/n) = g c ((n:ℂ)*τ) z := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h : IsPrimitiveRoot (ex (1/n)) n := by
    unfold ex; rw [← mul_div_assoc, mul_one]
    exact Complex.isPrimitiveRoot_exp n hn.ne'
  have e (i : ℕ) : ex ((i+z)/n) = ex (1/n) ^ i * ex (z/n) := by
    rw [← ex_nat, ← ex_add]
    congr 1; ring
  unfold g
  simp_rw [e]
  rw [smooth_dist hn h cn (ex_lt τ), ← ex_nat, ← ex_nat, mul_div_cancel₀ _ hn0]

/-- Full distribution, with no root-of-unity ambiguity even at 2. -/
theorem distribution (hn : 0 < n) (hc : c.Coprime 6) (cn : c.Coprime n)
    (τ : ℍ) (z : ℂ) :
    ∏ i ∈ range n, ∏ j ∈ range n, g c τ ((j+(i*τ+z))/n) = g c τ z := by
  simp_rw [hori hn cn]
  let σ : ℍ := ⟨n*τ, by simpa using mul_pos (show (0:ℝ) < n by exact_mod_cast hn) τ.2⟩
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht := τ.ne_zero
  have e (i : ℕ) : g c ((n:ℂ)*τ) (i*τ+z) =
      g c (ModularGroup.S • σ : ℍ) ((i+z/τ)/n) := by
    rw [show (i+z/τ)/n = (i*τ+z)/σ by change _ = _ / ((n:ℂ)*τ); field_simp, g_S hc]
  have es : (n:ℂ) * (ModularGroup.S • σ : ℍ) = (ModularGroup.S • τ : ℍ) := by
    rw [modular_S_smul, modular_S_smul]
    change (n:ℂ) * (-((n:ℂ)*τ))⁻¹ = (-(τ:ℂ))⁻¹
    field_simp
  simp_rw [e]
  rw [hori hn cn, es, g_S hc]

/-! ### Analytic coordinates -/

/-- Torus argument of a marking in the basis τ, 1. -/
def arg {N : ℕ} (q : Fin 2 → ZMod N) (τ : ℂ) :=
  ((q 0).val * τ + (q 1).val) / N

/-- Value of a smoothed Siegel unit. -/
def val (c : ℕ) {N : ℕ} (q : Fin 2 → ZMod N) (τ : ℂ) :=
  g c τ (arg q τ)

variable {N : ℕ} [NeZero N] {q : Fin 2 → ZMod N}

lemma val_lift (hc : c.Coprime 6) {a b : ℤ} (ha : (a : ZMod N) = q 0)
    (hb : (b : ZMod N) = q 1) (τ : ℍ) :
    val c q τ = g c τ ((a*τ+b)/N) := by
  have d (z : ℤ) : (N:ℤ) ∣ ((z : ZMod N).val:ℤ) - z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨u, hu⟩ := d a
  obtain ⟨v, hv⟩ := d b
  apply g_period hc
  unfold arg
  rw [← ha, ← hb]
  apply mem_lat.mpr
  refine ⟨u, v, ?_⟩
  have hN : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hu' := congrArg (Int.cast : ℤ → ℂ) hu
  have hv' := congrArg (Int.cast : ℤ → ℂ) hv
  push_cast at hu' hv'
  field_simp
  linear_combination -(τ:ℂ) * hu' - hv'

lemma safe (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) : c*arg q τ ∉ lat τ := by
  have h : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have e := tors_mem τ ((c:ℤ) * (q 0).val) ((c:ℤ) * (q 1).val) N h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at e
  simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] at e
  unfold arg
  rw [← mul_div_assoc, mul_add, ← mul_assoc, e]
  have hu : IsUnit (c : ZMod N) := (ZMod.unitOfCoprime _ hc.coprime).isUnit
  rintro ⟨h₀, h₁⟩
  apply hq
  ext i
  fin_cases i
  · exact (hu.mul_right_eq_zero).mp h₀
  · exact (hu.mul_right_eq_zero).mp h₁

lemma val_ne (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) : val c q τ ≠ 0 :=
  g_ne (safe hc hq τ)

lemma val_analytic (hc : Smooths c N) (hq : q ≠ 0) (τ : ℍ) :
    AnalyticAt ℂ (val c q) τ := by
  apply (g_joint (safe hc hq τ)).comp analyticAt_id
  unfold arg; fun_prop

open Matrix in
theorem val_modular (hc : c.Coprime 6) (q : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    val c q (γ • τ : ℍ) = val c (q ᵥ* (γ.val.map (Int.castRingHom _))) τ := by
  let v := fun i => ((q i).val : ℤ)
  have hv (i) : (v i : ZMod N) = q i := by simp [v]
  have e (i) : ((v ᵥ* γ.val) i : ZMod N) = (q ᵥ* (γ.val.map (Int.castRingHom _))) i := by
    simp [vecMul, dotProduct, hv]
  rw [val_lift hc (hv _) (hv _), val_lift hc (e _) (e _),
    ← g_modular hc γ τ, ← denom_linv, div_right_comm, mul_div_cancel_left₀ _ (denom_ne_zero _ _)]

/-- Smoothed first Bernoulli combination. -/
def J (c N r : ℕ) : ℤ :=
  c * (↑(c*r/N : ℕ) : ℤ) - B c

end OAI.NumberTheory.Transcendence.PeriodRelations.KugaSato.Siegel
end
end
end
