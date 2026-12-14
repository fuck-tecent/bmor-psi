import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part033TWordsExp
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part060Orbit
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part068ProBetti
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Integrals.WordDeriv
section

/-!
# Differential equations for word series
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Topology Filter

variable {α β : Type*} {b c : Bound}

theorem tendsto_iff {R T : Type*} [Zero R] [TopologicalSpace R]
    {f : T → Series R α b} {g : Series R α b} {p : Filter T} :
    Tendsto f p (𝓝 g) ↔ ∀ l, Tendsto (fun t => f t l) p (𝓝 (g l)) := by
  refine ⟨fun h l => ((continuous_get l).tendsto g).comp h, fun h => ?_⟩
  rw [coeffHomeomorph.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro w
  change Tendsto (fun t => (f t).coeff w) _ (𝓝 (g.coeff w))
  simpa only [coeff_eq] using h (w : List α)

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]

def HasCoeffDerivAt (f : K → Series ℂ α b) (f' : Series ℂ α b) (x : K) : Prop :=
  ∀ l, HasDerivAt (fun t => f t l) (f' l) x

variable {f g : K → Series ℂ α b} {f' g' : Series ℂ α b} {x : K}
namespace HasCoeffDerivAt

protected theorem mk (h : ∀ l : List α, b.Allows l.length →
    HasDerivAt (fun t => f t l) (f' l) x) :
    HasCoeffDerivAt f f' x := by
  intro l
  by_cases hl : b.Allows l.length
  · exact h _ hl
  · simp only [apply_long _ hl]
    exact hasDerivAt_const ..

theorem continuousAt (h : HasCoeffDerivAt f f' x) : ContinuousAt f x :=
  tendsto_iff.mpr (fun l => (h l).continuousAt)

theorem unique (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt f g' x) :
    f' = g' := ext fun l _ => (h l).unique (k l)

theorem congr (h : HasCoeffDerivAt f f' x) (he : g =ᶠ[𝓝 x] f) :
    HasCoeffDerivAt g f' x :=
  fun l => (h l).congr_of_eventuallyEq (he.fun_comp (fun q => q l))

theorem const (q : Series ℂ α b) (x : K) :
    HasCoeffDerivAt (fun _ => q) 0 x :=
  fun _ => by rw [zero_apply]; exact hasDerivAt_const ..

theorem add (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t + g t) (f' + g') x := by
  intro l
  simp only [add_apply]
  exact (h l).add (k l)

theorem mul (h : HasCoeffDerivAt f f' x) (k : HasCoeffDerivAt g g' x) :
    HasCoeffDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  refine .mk fun l hl => ?_
  simp only [add_apply, mul_apply _ _ hl, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun p _ => (h p.1).mul (k p.2))

theorem mul_const (h : HasCoeffDerivAt f f' x) (q : Series ℂ α b) :
    HasCoeffDerivAt (fun t => f t * q) (f' * q) x := by
  simpa using h.mul (.const q x)

theorem smul_const {a : K → ℂ} {a' : ℂ} (q : Series ℂ α b)
    (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => a t • q) (a' • q) x := by
  intro l
  simp only [smul_apply]
  exact ha.mul_const _

theorem comp {a : K → ℂ} {a' : ℂ} {F : ℂ → Series ℂ α b}
    (h : HasCoeffDerivAt F f' (a x)) (ha : HasDerivAt a a' x) :
    HasCoeffDerivAt (fun t => F (a t)) (a' • f') x := by
  intro l
  rw [smul_apply]
  exact (h l).scomp x ha

theorem relabel (i : β → α) (h : HasCoeffDerivAt f f' x) :
    HasCoeffDerivAt (fun t => Series.relabel i (f t)) (Series.relabel i f') x := by
  intro l
  simp only [relabel_apply]
  exact h _

end HasCoeffDerivAt

end

private theorem exp_deriv_zero {q : Series ℂ α b} (hq : aug q = 0) :
    HasCoeffDerivAt (fun t : ℂ => exp (t • q)) q 0 := by
  intro l
  simp only [exp, univariate_apply, map_smul, pos_of_aug_zero hq, smul_pow,
    sum_apply, smul_apply, smul_eq_mul]
  suffices H : q l = ∑ i ∈ Finset.range (l.length+1),
      algebraMap ℚ ℂ (i.factorial : ℚ)⁻¹ * ((i * (0 : ℂ) ^ (i-1)) * (q ^ i) l) by
    exact H.symm ▸ HasDerivAt.fun_sum
      (fun i _ => ((hasDerivAt_pow i (0 : ℂ)).mul_const _).const_mul _)
  cases l with
  | nil => simp [← aug_apply, hq]
  | cons a l =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp
    · intro i _ hi
      by_cases h : i = 0
      · simp [h]
      · simp [zero_pow (show i-1 ≠ 0 by omega)]

theorem exp_add_smul (q : Series ℂ α b) (s t : ℂ) :
    exp ((s + t) • q) = exp (s • q) * exp (t • q) := by
  rw [add_smul]
  exact exp_add (((Commute.refl q).smul_left _).smul_right _)

theorem exp_deriv {q : Series ℂ α b} (hq : aug q = 0) (z : ℂ) :
    HasCoeffDerivAt (fun t => exp (t • q)) (q * exp (z • q)) z := by
  have h : HasCoeffDerivAt (fun t => exp (t • q)) q ((fun t => t - z) z) := by
    simpa using exp_deriv_zero hq
  simpa only [one_smul, ← exp_add_smul, sub_add_cancel] using
    (h.comp (a := fun t => t-z) ((hasDerivAt_id' z).sub_const z)).mul_const (exp (z • q))

section

variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
  {f g : K → Series ℂ α b} {s : Set K} {x : K}

theorem coeff_unique
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (h : ∀ l : List α, b.Allows l.length →
      (∀ z ∈ s, ∀ w : List α, w.length < l.length → f z w = g z w) →
      ∀ z ∈ s, ∃ d, HasDerivAt (fun t => f t l) d z ∧ HasDerivAt (fun t => g t l) d z) :
    s.EqOn f g := by
  suffices ∀ l : List α, b.Allows l.length → ∀ z ∈ s, f z l = g z l from
    fun _ hz => ext fun _ hl => this _ hl _ hz
  intro l
  induction l using WellFounded.induction (measure (fun l : List α => l.length)).wf with
  | h l ih =>
    intro hl
    specialize h l hl (fun z hz w hw => ih w hw (hl.mono hw.le) z hz)
    choose d hf hg using h
    exact fun _ hz => hs.eqOn_of_deriv_eq hc
      (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hg z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hf z hz).deriv.trans (hg z hz).deriv.symm) hx (by rw [he]) hz

end

section

variable {R : Type*} [CommSemiring R] {a u v : Series R α b} {l : List α}

theorem left_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (a * u) l = (a * v) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases p with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

theorem right_mul_congr_short (ha : aug a = 0) (hl : b.Allows l.length)
    (he : ∀ w : List α, w.length < l.length → u w = v w) :
    (u * a) l = (v * a) l := by
  rw [mul_apply _ _ hl, mul_apply _ _ hl]
  apply Finset.sum_congr rfl
  rintro ⟨p, q⟩ h
  simp only [mem_splits] at h
  subst l
  cases q with
  | nil => simp [← aug_apply, ha]
  | cons => dsimp; rw [he _ (by simp)]

end

theorem ode_unique {K : Type*} [RCLike K] [NormedAlgebra K ℂ]
    {f g : K → Series ℂ α b} {s : Set K} {x : K}
    (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s) (he : f x = g x)
    (a : K → Series ℂ α b) (ha : ∀ z ∈ s, aug (a z) = 0)
    (hf : ∀ z ∈ s, HasCoeffDerivAt f (a z * f z) z)
    (hg : ∀ z ∈ s, HasCoeffDerivAt g (a z * g z) z) :
    s.EqOn f g := by
  refine coeff_unique hs hc hx he fun l hl h z hz => ⟨_, hf z hz l, ?_⟩
  rw [left_mul_congr_short (ha z hz) hl (h z hz)]
  exact hg z hz l

end Series

open Series Analytic

section

variable {C α : Type*} [TopologicalSpace C] [Plots C] [IsAnalyticCurve C]
  {b : Bound} {s : Set ℂ}

-- A horizontal section on s gives a formula for holonomy along paths in s.

variable {p : ℂ → C} (hp : ∀ z ∈ s, HolAt p z)

def plotMap : C(s, C) :=
  ⟨fun z => p z, continuous_iff_continuousAt.mpr fun z =>
    (hp _ z.prop).continuousAt.comp continuous_subtype_val.continuousAt⟩

theorem horizontal_transport (hs : IsOpen s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    {x y : s} (γ : πpath x y) :
    F y = holonomy b ω (γ.map (plotMap hp)) * F x := by
  have : IsAnalyticCurve s := .of_isOpen hs
  have hplot : ∀ z, HolAt (plotMap hp) z :=
    fun z => (hp _ z.prop).comp regAt_subtype_val
  rw [holonomy_map _ _ _ _ hplot]
  refine holonomy_unique (x := x) _ (fun z _ => F z) ?_ ?_ γ
  · exact fun {z} _ => (he _ z.prop).trans (he _ x.prop).symm
  intro z _ a l hl
  refine ⟨fun w => F w (a::l), ⟨_, Filter.univ_mem, fun _ _ _ => rfl⟩, ?_⟩
  rintro q t rfl hq
  let f (t : ℂ) : ℂ := q t
  have hf : AnalyticAt ℂ f t := (regAt_subtype_val.comp hq).analyticAt
  dsimp only
  rw [OneForm.pull_eval _ _ _ hq]
  change HasDerivAt _ ((ω a).eval (p ∘ f) _ * F (f t) l) _
  have h' := h _ (q t).prop (a::l)
  rw [letters_mul _ _ _ _ hl] at h'

  rw [OneForm.comp _ (hp _ (q t).prop) hf, mul_right_comm]
  exact h'.comp t hf.differentiableAt.hasDerivAt

include hp in
theorem exists_horizontal_transport (hs : IsOpen s) (hc : IsPathConnected s)
    (ω : α → OneForm C) (F : ℂ → Series ℂ α b)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F (letters (fun i => (ω i).eval p z) * F z) z)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : πpath (p x) (p y), F y = holonomy b ω γ * F x := by
  have : PathConnectedSpace s := isPathConnected_iff_pathConnectedSpace.mp hc
  exact ⟨_, horizontal_transport hp hs ω F he h
    (.mk (PathConnectedSpace.somePath ⟨x, hx⟩ ⟨y, hy⟩))⟩

end

end OAI.NumberTheory.Transcendence.Curves

namespace OAI.NumberTheory.Transcendence.Curves
namespace Series

open Analytic Topology Filter Set

private theorem primitive {s : Set ℂ} (hs : IsOpen s) [SimplyConnectedSpace s]
    {x : ℂ} (hx : x ∈ s) (y : ℂ) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g s) :
    ∃ f : ℂ → ℂ, f x = y ∧ ∀ z ∈ s, HasDerivAt f (g z) z := by
  have := IsAnalyticCurve.of_isOpen hs
  have h : ∀ z : s, HolAt (fun w : s => g w) z :=
    fun z => (holAt_iff.mpr (hg z z.prop)).comp regAt_subtype_val
  let ω := OneForm.mul _ h (OneForm.d Subtype.val (fun _ => regAt_subtype_val))
  obtain ⟨f, hf, he⟩ := exists_primitive (⟨x, hx⟩ : s) ω (by
    intro γ; rw [Subsingleton.elim γ (.refl _)]; simp)
  classical
  let p (z : ℂ) : s := if h : z ∈ s then ⟨z, h⟩ else ⟨x, hx⟩
  refine ⟨fun z => f (p z) - f (p x) + y, by simp, fun z hz => ?_⟩
  have pe : Subtype.val ∘ p =ᶠ[𝓝 z] id := (hs.eventually_mem hz).mono (by
    intro t ht; simp [p, ht])

  have hp : HolAt p z := regAt_subtype.mpr (holAt_iff.mpr (analyticAt_id.congr pe.symm))
  have e : deriv (f ∘ p) z = g z := by
    rw [← OneForm.d_eval f hf hp, he]
    unfold ω
    rw [OneForm.mul_eval, OneForm.d_eval _ _ hp, pe.deriv_eq]
    simp [p, hz]
  rw [← e]
  exact ((((hf _).comp hp).analyticAt.differentiableAt.hasDerivAt).sub_const _).add_const _

theorem analytic_ext_except {s : Set ℂ} {x : ℂ} {f g : ℂ → ℂ}
    (hs : IsOpen s) (hf : AnalyticOnNhd ℂ f s) (hg : AnalyticOnNhd ℂ g s)
    (h : ∀ z ∈ s, z ≠ x → f z = g z) :
    ∀ z ∈ s, f z = g z := by
  intro z hz
  obtain rfl | hx := eq_or_ne z x
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hf z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (show f =ᶠ[𝓝[≠] z] g by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hz),
          self_mem_nhdsWithin] with w hw hne using h w hw hne)
  · exact h z hz hx

variable {α : Type*}

/-- Solve triangular constraints by recursion. `step i f` chooses `y`
which solves the constraint at step `i` given any sequence coinciding with
`f` in earlier steps. -/
theorem solve_triangular {ι : Type*} {r : ι → ι → Prop} (hr : WellFounded r)
    {M : ι → Type*} (init : ∀ i, M i)
    (P : (i : ι) → (∀ j, M j) → M i → Prop)
    (step : ∀ i (f : ∀ j, M j), ∃ y, ∀ g : ∀ j, M j, (∀ j, r j i → g j = f j) → P i g y) :
    ∃ f : ∀ i, M i, ∀ i, P i f (f i) := by
  classical
  choose ψ h using step
  let step' i (F : ∀ j, r j i → M j) := ψ i (fun j => if h : r j i then F j h else init j)
  refine ⟨hr.fix step', fun i => ?_⟩
  rw [hr.fix_eq step' i]
  exact h _ _ _ (fun _ hj => by rw [dite_eq_left hj])

structure IsLogGauge (s : Set ℂ) (x : ℂ) (A G : ℂ → Words ℂ α) : Prop where
  analytic (l) : AnalyticOnNhd ℂ (fun z => G z l) s
  center : G x = 1
  eqn (z : ℂ) (hz : z ∈ s) (hne : z ≠ x) :
    HasCoeffDerivAt G ((z-x)⁻¹ • (A z * G z - G z * A x)) z

theorem analytic_mul {s : Set ℂ} {f g : ℂ → Words ℂ α}
    (hf : ∀ l, AnalyticOnNhd ℂ (fun z => f z l) s)
    (hg : ∀ l, AnalyticOnNhd ℂ (fun z => g z l) s)
    (l : List α) : AnalyticOnNhd ℂ (fun z => (f z * g z) l) s := by
  simp_rw [mul_apply _ _ (show Bound.top.Allows l.length by simp)]
  exact Finset.analyticOnNhd_fun_sum _ (fun _ _ => (hf _).mul (hg _))

variable {s : Set ℂ} {x : ℂ} {A G H : ℂ → Words ℂ α}

private theorem rhs_congr {F H A R : Words ℂ α} (ha : aug A = 0) (hr : aug R = 0)
    (d : ℂ) (l : List α) (he : ∀ w : List α, w.length < l.length → F w = H w) :
    (d • (A * F - F * R)) l = (d • (A * H - H * R)) l := by
  simp only [smul_apply, sub_apply]
  rw [left_mul_congr_short ha (by simp) he, right_mul_congr_short hr (by simp) he]

theorem IsLogGauge.unique (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hG : IsLogGauge s x A G) (hH : IsLogGauge s x A H) : EqOn G H s := by
  refine coeff_unique hs hc hx (hG.center.trans hH.center.symm) ?_
  intro l _ hh z hz
  refine ⟨_, ((hG.analytic l) z hz).differentiableAt.hasDerivAt, ?_⟩
  have e := analytic_ext_except (x := x) hs (hG.analytic l).deriv (hH.analytic l).deriv
    (fun w hw hn => by
      rw [(hG.eqn w hw hn l).deriv, (hH.eqn w hw hn l).deriv]
      exact rhs_congr (ha w hw) (ha x hx) _ _ (hh w hw)) z hz
  rw [e]
  exact (hH.analytic l z hz).differentiableAt.hasDerivAt

theorem IsLogGauge.aug (hs : IsOpen s) (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : ∀ z ∈ s, Series.aug (A z) = 0)
    (hG : IsLogGauge s x A G) (z : ℂ) (hz : z ∈ s) :
    Series.aug (G z) = 1 := by
  have h : ∀ w ∈ s, deriv (fun u => G u []) w = 0 :=
    analytic_ext_except (x := x) hs (hG.analytic []).deriv analyticOnNhd_const
      (fun w hw hn => by rw [(hG.eqn w hw hn []).deriv]; simp [← aug_apply, ha w hw, ha x hx])
  simpa [hG.center, aug_apply] using hs.is_const_of_deriv_eq_zero hc
    (hG.analytic []).differentiableOn (fun _ => h _) hz hx

theorem exists_log_gauge (hs : IsOpen s) [SimplyConnectedSpace s] (hx : x ∈ s)
    (ha : ∀ z ∈ s, aug (A z) = 0)
    (hA : ∀ l, AnalyticOnNhd ℂ (fun z => A z l) s) :
    ∃ G, IsLogGauge s x A G := by
  let c (l : List α) := (1 : Words ℂ α) l
  let M l := { f : ℂ → ℂ // AnalyticOnNhd ℂ f s ∧ f x = c l }
  let G (f : ∀ l, M l) (z) : Words ℂ α := of (fun l => (f l).val z)
  have val f z l : G f z l = (f l).val z := of_apply _ (by simp)
  have center f : G f x = 1 := ext fun _ _ => (val ..).trans (f _).prop.2
  have an f l : AnalyticOnNhd ℂ (fun z => G f z l) s := by
    simp_rw [val]
    exact (f l).prop.1
  let P l (f : ∀ l, M l) (y : M l) : Prop :=
    ∀ z ∈ s, z ≠ x → HasDerivAt y.val
      (((z-x)⁻¹ • (A z * G f z - G f z * A x)) l) z
  suffices ∃ f, ∀ l, P l f (f l) by
    obtain ⟨f, hf⟩ := this
    refine ⟨G f, an f, center f, fun z hz hn l => ?_⟩
    simp_rw [val]
    exact hf l z hz hn
  refine solve_triangular (M := M) (measure List.length).wf
    (fun l => ⟨fun _ => c l, analyticOnNhd_const, rfl⟩) P ?_
  intro l f
  let N z := (A z * G f z - G f z * A x) l
  have anN : AnalyticOnNhd ℂ N s := by
    unfold N
    simp_rw [sub_apply]
    exact (analytic_mul hA (an f) l).sub
      (analytic_mul (an f) (g := fun _ => A x) (fun _ => analyticOnNhd_const) l)
  have N0 : N x = 0 := by simp [N, center]
  have anD : AnalyticOnNhd ℂ (dslope N x) s :=
    ((Complex.differentiableOn_dslope (hs.mem_nhds hx)).mpr anN.differentiableOn).analyticOnNhd hs
  obtain ⟨y, hy, dy⟩ := primitive hs hx (c l) anD
  have any : AnalyticOnNhd ℂ y s :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (dy z hz).differentiableAt.differentiableWithinAt) hs
  refine ⟨⟨y, any, hy⟩, fun g hg z hz hn => ?_⟩
  have he w (hw : w.length < l.length) : G g z w = G f z w := by
    rw [val, val, hg w hw]
  rw [rhs_congr (ha z hz) (ha x hx) _ _ he, smul_apply, smul_eq_mul]
  specialize dy z hz
  rw [dslope_of_ne _ hn, slope_def_field, N0, sub_zero, div_eq_inv_mul] at dy
  exact dy

section

variable {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ] {b : Bound}

/-- Undo a logarithmic gauge transformation. -/
theorem HasCoeffDerivAt.frame {z : K} {G : K → Series ℂ α b} {w : K → ℂ} {d : ℂ}
    {Q R : Series ℂ α b} (hR : aug R = 0)
    (hw : HasDerivAt w d z)
    (h : HasCoeffDerivAt G (Q * G z - d • (G z * R)) z) :
    HasCoeffDerivAt (fun t => G t * exp (w t • R))
      (Q * (G z * exp (w z • R))) z := by
  simpa only [sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, sub_add_cancel]
    using h.mul ((exp_deriv hR (w z)).comp (a := w) hw)

end

end Series
end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.PoleGauge
section

/-!
# Tangential holonomy on a punctured line, I: gauge solution at a finite endpoint

Alphabet: the finite poles `p i`; forms `dlog(z-p i)`. For `x` an arbitrary
center, take the star domain obtained by cutting the plane from every finite
pole (other than `x`) out along the ray away from `x`. On it take the holomorphic
gauge `G`, normalized to `1` at `x`, reducing the KZ system to `R dlog(z-x)`
with `R = X i` if `x = p i` and zero if `x` is ordinary. The resulting frame
`F(z, w) = G(z) * exp(w • R)` will describe transport from the endpoint
`(x, d)`, for `w` a logarithm of `(z-x)/d`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- Slitted domain centered at `x`. -/
def slit (x : ℂ) : Set ℂ :=
  {z | ∀ i, x ≠ p i → (z-p i) / (x-p i) ∈ Complex.slitPlane}

variable (x : ℂ)

theorem mem_slit : x ∈ slit p x := by
  intro i hi
  simp [sub_ne_zero.mpr hi]

theorem isOpen_slit [Finite α] : IsOpen (slit p x) := by
  apply isOpen_iff_forall_mem_open.mpr
  let U (i : {i | x ≠ p i}) :=
    (fun z => (z - p i) / (x - p i)) ⁻¹' Complex.slitPlane
  intro z hz
  exact ⟨⋂ i, U i, fun w hw i hi => mem_iInter.mp hw ⟨i, hi⟩,
    isOpen_iInter_of_finite (fun i => Complex.isOpen_slitPlane.preimage (by fun_prop)),
    mem_iInter.mpr (fun i => hz i i.prop)⟩

theorem starConvex_slit : StarConvex ℝ x (slit p x) := by
  intro z hz a b ha hb he i hi
  have := Complex.starConvex_one_slitPlane (hz i hi) ha hb he
  rw [show a • x + b • z - p i = a • (x - p i) + b • (z - p i) by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, he, one_smul], add_div, smul_div_assoc, smul_div_assoc, div_self (sub_ne_zero.mpr hi)]
  exact this

theorem connected_slit : IsPathConnected (slit p x) :=
  (starConvex_slit p x).isPathConnected (mem_slit p x)

theorem sub_ne_zero_of_slit {z} (hz : z ∈ slit p x) (i : α) (hi : x ≠ p i) :
    z - p i ≠ 0 :=
  fun h => Complex.slitPlane_ne_zero (hz i hi) (by rw [h, zero_div])

theorem ordinary_of_slit {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    z ∈ poleDomain p := by
  rintro ⟨i, rfl⟩
  exact sub_ne_zero_of_slit p x hz i hne.symm (by simp)

theorem slit_subset (hx : x ∈ poleDomain p) : slit p x ⊆ poleDomain p := by
  intro z hz
  obtain rfl | he := eq_or_ne z x
  · exact hx
  · exact ordinary_of_slit p x hz he

theorem slit_of_segment {z}
    (h : ∀ i, x ≠ p i → p i ∉ segment ℝ x z) : z ∈ slit p x := by
  intro i hi
  let r := (z - p i) / (x - p i)
  by_contra hn
  have h0 : r.re ≤ 0 := le_of_not_gt (fun hr => hn (.inl hr))
  have hr : (r.re : ℂ) = r :=
    Complex.ext (by simp) (by
      simp only [Complex.ofReal_im]
      exact (not_not.mp (fun h => hn (.inr h))).symm)
  have he : (r.re : ℂ) * (x - p i) = z - p i := by
    rw [hr, div_mul_cancel₀ _ (sub_ne_zero.mpr hi)]
  have hd : 0 < 1-r.re := by linarith
  apply h i hi
  refine ⟨-r.re / (1-r.re), 1/(1-r.re), div_nonneg (neg_nonneg.mpr h0) hd.le, by positivity, ?_, ?_⟩
  · field_simp; ring
  · simp only [Complex.real_smul]
    push_cast
    have hn : 1 - (r.re : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    linear_combination -he

/-- Matrix-free connection coefficient at an ordinary point. -/
def coeff (z : ℂ) : Words ℂ α :=
  letters (fun i => (z - p i)⁻¹)

@[simp] theorem aug_coeff (z) : aug (coeff p z) = 0 := by simp [coeff]

theorem analytic_coeff {z} (hz : z ∈ poleDomain p) (l) :
    AnalyticAt ℂ (fun t => coeff p t l) z := by
  rcases l with _|⟨i, _|_⟩ <;> simp [coeff]
  · exact analyticAt_const
  · exact (analyticAt_id.sub analyticAt_const).inv
      (sub_ne_zero.mpr (fun h => hz ⟨i, h.symm⟩))
  · exact analyticAt_const

/-- Coefficient against `dlog(z-x)`. -/
def scaled (z : ℂ) : Words ℂ α :=
  letters (fun i => if x = p i then 1 else (z-x)/(z-p i))

abbrev residue : Words ℂ α := scaled p x x

@[simp] theorem aug_scaled (z) : aug (scaled p x z) = 0 := by simp [scaled]
@[simp] theorem aug_residue : aug (residue p x) = 0 := aug_scaled ..

theorem residue_singleton (i) :
    residue p x [i] = if x = p i then 1 else 0 := by simp [residue, scaled]

theorem residue_eq_zero (hx : x ∈ poleDomain p) : residue p x = 0 := by
  have h (i) : x ≠ p i := fun e => hx ⟨i, e.symm⟩
  simp [residue, scaled, h]

theorem residue_eq_X (i : α) (hx : x = p i) : residue p x = X i := by
  classical
  subst x
  rw [residue, scaled, ← letters_pi_single]
  congr 1
  funext j
  simp [Pi.single_apply, eq_comm]

theorem scaled_eq_smul {z : ℂ} (hne : z ≠ x) :
    scaled p x z = (z - x) • coeff p z := by
  rw [scaled, coeff, ← letters_smul]
  congr 1
  funext i
  split
  · next hi => rw [← hi, mul_inv_cancel₀ (sub_ne_zero.mpr hne)]
  · rw [div_eq_mul_inv]

set_option maxHeartbeats 800000 in
theorem analytic_scaled (l) :
    AnalyticOnNhd ℂ (fun z => scaled p x z l) (slit p x) := by
  intro z hz
  rcases l with _|⟨i, _|_⟩ <;> simp [scaled]
  · exact analyticAt_const
  · by_cases hi : x = p i
    · simp_rw [ite_eq_left hi]; exact analyticAt_const
    · simp_rw [ite_eq_right hi]
      exact (analyticAt_id.sub (analyticAt_const (v := x))).div
        (analyticAt_id.sub (analyticAt_const (v := p i))) (sub_ne_zero_of_slit p x hz i hi)
  · exact analyticAt_const

variable [Finite α]

theorem exists_gauge :
    ∃ G, IsLogGauge (slit p x) x (scaled p x) G := by
  have : ContractibleSpace (slit p x) :=
    (starConvex_slit p x).contractibleSpace ⟨_, mem_slit p x⟩
  exact exists_log_gauge (isOpen_slit p x) (mem_slit p x)
    (fun _ _ => aug_scaled ..) (analytic_scaled p x)

def gauge : ℂ → Words ℂ α := (exists_gauge p x).choose

theorem gauge_spec : IsLogGauge (slit p x) x (scaled p x) (gauge p x) :=
  (exists_gauge p x).choose_spec

theorem analytic_gauge (l) : AnalyticOnNhd ℂ (fun z => gauge p x z l) (slit p x) :=
  (gauge_spec p x).analytic l

@[simp] theorem gauge_center : gauge p x x = 1 := (gauge_spec p x).center

theorem aug_gauge {z} (hz : z ∈ slit p x) : aug (gauge p x z) = 1 :=
  (gauge_spec p x).aug (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) z hz

theorem gauge_unique {H} (h : IsLogGauge (slit p x) x (scaled p x) H) :
    EqOn (gauge p x) H (slit p x) :=
  (gauge_spec p x).unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => aug_scaled ..) h

theorem deriv_gauge_ne {z} (hz : z ∈ slit p x) (hne : z ≠ x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z -
      (z-x)⁻¹ • (gauge p x z * residue p x)) z := by
  have h := (gauge_spec p x).eqn z hz hne
  rw [scaled_eq_smul p x hne, smul_sub, smul_mul_assoc,
    inv_smul_smul₀ (sub_ne_zero.mpr hne)] at h
  exact h

theorem deriv_gauge (hx : x ∈ poleDomain p) {z} (hz : z ∈ slit p x) :
    HasCoeffDerivAt (gauge p x) (coeff p z * gauge p x z) z := by
  intro l
  have hc : ∀ m, AnalyticOnNhd ℂ (fun z => coeff p z m) (slit p x) :=
    fun _ _ hw => analytic_coeff p (slit_subset p x hx hw) _
  have h := analytic_ext_except (x := x) (isOpen_slit p x)
    ((analytic_gauge p x l).deriv)
    (analytic_mul hc (analytic_gauge p x) l)
    (fun _ hw hn => by simpa [residue_eq_zero p x hx] using (deriv_gauge_ne p x hw hn l).deriv)
    z hz
  rw [← h]
  exact (analytic_gauge p x l z hz).differentiableAt.hasDerivAt

def frame (z w : ℂ) : Words ℂ α :=
  gauge p x z * exp (w • residue p x)

theorem aug_frame {z} (hz : z ∈ slit p x) (w) : aug (frame p x z w) = 1 := by
  simp [frame, aug_gauge p x hz]

theorem frame_eq_gauge (hx : x ∈ poleDomain p) (z w) :
    frame p x z w = gauge p x z := by simp [frame, residue_eq_zero p x hx]

theorem frame_add (z w u) :
    frame p x z (w+u) = frame p x z w * exp (u • residue p x) := by
  simp [frame, exp_add_smul, mul_assoc]

theorem deriv_frame {K : Type*} [NontriviallyNormedField K] [NormedAlgebra K ℂ]
    {z w : K → ℂ} {t : K} (hz : z t ∈ slit p x) (hne : z t ≠ x) {d : ℂ}
    (hd : HasDerivAt z d t) (hw : HasDerivAt w (d / (z t-x)) t) :
    HasCoeffDerivAt (fun u => frame p x (z u) (w u))
      ((d • coeff p (z t)) * frame p x (z t) (w t)) t := by
  apply HasCoeffDerivAt.frame (aug_residue p x) hw
  simpa only [smul_sub, smul_mul_assoc, smul_smul, div_eq_mul_inv] using
    (deriv_gauge_ne p x hz hne).comp hd

private theorem gauge_letter_deriv {z} (hz : z ∈ slit p x) (hne : z ≠ x) (i) :
    HasDerivAt (fun t => gauge p x t [i])
      (if x = p i then 0 else (z - p i)⁻¹) z := by
  have d := deriv_gauge_ne p x hz hne [i]
  rw [Series.sub_apply, Series.smul_apply, Series.mul_singleton, Series.mul_singleton,
    aug_gauge p x hz, residue_singleton] at d
  split
  · next hi => simpa [coeff, hi] using d
  · next hi => simpa [coeff, hi] using d

theorem gauge_letter {z} (hz : z ∈ slit p x) (i) :
    gauge p x z [i] = Complex.log ((z - p i)/(x - p i)) := by
  let f t := Complex.log ((t - p i)/(x - p i))
  have d (t) (ht : t ∈ slit p x) :
      HasDerivAt f (if x = p i then 0 else (t - p i)⁻¹) t := by
    unfold f
    split
    · next he => simp [he]; exact hasDerivAt_const ..
    · next he =>
        convert (((hasDerivAt_id' t).sub_const (p i)).div_const (x - p i)).clog (ht i he) using 1
        have := sub_ne_zero.mpr he
        field_simp
  have df : DifferentiableOn ℂ f (slit p x) :=
    fun t ht => (d t ht).differentiableAt.differentiableWithinAt
  have h := analytic_gauge p x [i]
  refine (isOpen_slit p x).eqOn_of_deriv_eq
    (connected_slit p x).isConnected.isPreconnected h.differentiableOn df
    (fun _ hw => analytic_ext_except (x := x) (isOpen_slit p x) h.deriv
      (df.analyticOnNhd (isOpen_slit p x)).deriv
      (fun t ht hn => (gauge_letter_deriv p x ht hn i).deriv.trans (d t ht).deriv.symm) _ hw)
    (mem_slit p x) ?_ hz
  simp [f]

theorem frame_letter {z} (hz : z ∈ slit p x) (w) (i) :
    frame p x z w [i] =
      if x = p i then w else Complex.log ((z - p i)/(x - p i)) := by
  rw [frame, Series.mul_singleton, aug_gauge p x hz, gauge_letter p x hz, aug_exp,
    exp_apply_singleton, Series.smul_apply, residue_singleton]
  by_cases h : x = p i <;> simp [h]

section

open Analytic

theorem pole_transport {s : Set ℂ} (hs : IsOpen s) (f d : ℂ → ℂ)
    (hf : ∀ z ∈ s, HasDerivAt f (d z) z)
    (F : ℂ → Words ℂ α)
    (he : ∀ z ∈ s, aug (F z) = 1)
    (h : ∀ z ∈ s, HasCoeffDerivAt F ((d z • coeff p (f z)) * F z) z)
    (φ : C(s, poleDomain p)) (hφ : ∀ z, (φ z : ℂ) = f z)
    {a b : s} (γ : πpath a b) :
    F b = poleHolonomy p .top (γ.map φ) * F a := by
  classical
  let ψ (z : ℂ) := if hz : z ∈ s then φ ⟨z, hz⟩ else φ a
  let g z := (ψ z : ℂ)
  have hg z (hz : z ∈ s) : g z = f z := by simp [g, ψ, hz, hφ]
  have dg z (hz : z ∈ s) : HasDerivAt g (d z) z :=
    (hf z hz).congr_of_eventuallyEq ((hs.eventually_mem hz).mono hg)
  have an : AnalyticOnNhd ℂ g s := DifferentiableOn.analyticOnNhd
    (fun z hz => (dg z hz).differentiableAt.differentiableWithinAt) hs
  have hp z (hz : z ∈ s) : HolAt ψ z :=
    regAt_subtype.mpr (holAt_iff.mpr (an z hz))
  have hplot : plotMap hp = φ := by
    apply ContinuousMap.ext
    rintro ⟨z, hz⟩
    exact dite_eq_left hz
  rw [← hplot]
  refine horizontal_transport hp hs (poleForm p) F he ?_ γ
  intro z hz
  convert h z hz using 1
  rw [coeff, ← letters_smul]
  congr 2
  funext i
  rw [poleForm_eval p i (hp z hz)]
  change deriv g z / (g z - p i) = _
  rw [(dg z hz).deriv, hg _ hz, div_eq_mul_inv]

theorem gauge_transport (hx : x ∈ poleDomain p)
    {a b : slit p x} (γ : πpath a b) :
    gauge p x b = poleHolonomy p .top (γ.map (.inclusion (slit_subset p x hx))) * gauge p x a :=
  pole_transport p (isOpen_slit p x) id (fun _ => 1)
    (fun z _ => hasDerivAt_id z)
    (gauge p x) (fun _ hz => aug_gauge p x hz)
    (fun _ hz => by rw [one_smul]; exact deriv_gauge p x hx hz)
    _ (fun _ => rfl) γ

end

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

/-- Finite endpoint with nonzero tangent; tangent ignored on the ordinary locus. -/
abbrev Endpoint (k : Type*) [Field k] := k × kˣ

namespace Endpoint

variable {k k' : Type*} [Field k] [Field k']

open Classical in
def gap (x : Endpoint k) (a : k) : k :=
  if x.1 = a then x.2 else x.1 - a

theorem gap_eq (x : Endpoint k) : gap x x.1 = x.2 := by simp [gap]

theorem gap_ne (x : Endpoint k) {a : k} (h : x.1 ≠ a) :
    gap x a = x.1 - a := ite_eq_right h

theorem gap_nonzero (x : Endpoint k) (a : k) : gap x a ≠ 0 := by
  unfold gap
  split
  · exact x.2.ne_zero
  · exact sub_ne_zero.mpr ‹_›

def map (σ : k →+* k') (x : Endpoint k) : Endpoint k' :=
  (σ x.1, Units.map σ.toMonoidHom x.2)

@[simp] theorem fst_map (σ : k →+* k') (x : Endpoint k) :
    (map σ x).1 = σ x.1 := rfl

@[simp] theorem snd_map (σ : k →+* k') (x : Endpoint k) :
    ((map σ x).2 : k') = σ x.2 := rfl

theorem gap_map (σ : k →+* k') (x : Endpoint k) (a : k) :
    gap (map σ x) (σ a) = σ (gap x a) := by
  by_cases h : x.1 = a
  · subst a; rw [gap_eq x]; simpa using gap_eq (map σ x)
  · rw [gap_ne _ (by exact σ.injective.ne h), gap_ne _ h]; simp

end Endpoint

namespace Tangent

open Set Series

variable {α : Type} (p : α ↪ ℂ) (x : Endpoint ℂ)

/-- An ordinary point of comparison with the endpoint, in the slit domain.
At a pole endpoint we use a logarithmic coordinate `w`. -/
structure Anchor where
  z : poleDomain p
  w : ℂ
  slit_mem : (z : ℂ) ∈ slit p x.1
  log_eq : x.1 ∈ poleDomain p ∨ (z : ℂ) - x.1 = Complex.exp w * x.2

def Anchor.ordinary (hx : x.1 ∈ poleDomain p) : Anchor p x :=
  ⟨⟨_, hx⟩, 0, mem_slit p x.1, .inl hx⟩

def Anchor.ofLog (z w : ℂ)
    (hz : z ∈ slit p x.1) (he : z - x.1 = Complex.exp w * x.2) :
    Anchor p x :=
  ⟨⟨z, ordinary_of_slit p x.1 hz (sub_ne_zero.mp (by rw [he]; simp))⟩, w, hz, .inr he⟩

def ray (w : ℂ) := x.1 + Complex.exp w * x.2

theorem ray_sub (w : ℂ) : ray x w - x.1 = Complex.exp w * x.2 := by simp [ray]

theorem ray_ne (w : ℂ) : ray x w ≠ x.1 :=
  sub_ne_zero.mp (by rw [ray_sub]; simp)

theorem continuous_ray : Continuous (ray x) := by unfold ray; fun_prop

theorem deriv_ray (w) : HasDerivAt (ray x) (Complex.exp w * x.2) w :=
  ((Complex.hasDerivAt_exp w).mul_const _).const_add _

def logDomain : Set ℂ := ray x ⁻¹' slit p x.1

def rayMap : C(logDomain p x, poleDomain p) where
  toFun w := ⟨ray x w, ordinary_of_slit p x.1 w.prop (ray_ne x w)⟩
  continuous_toFun := ((continuous_ray x).comp continuous_subtype_val).subtype_mk _

theorem mem_logDomain_shift {w : ℂ} (hw : w ∈ logDomain p x)
    {r : ℝ} (hr : r ≤ 0) :
    w + r ∈ logDomain p x := by
  have h1 : Real.exp r ≤ 1 := Real.exp_le_one_iff.mpr hr
  have h := starConvex_slit p x.1 (show ray x w ∈ slit p x.1 from hw)
    (sub_nonneg.mpr h1) (Real.exp_pos r).le (sub_add_cancel _ _)
  have he : (1 - Real.exp r) • x.1 + Real.exp r • ray x w = ray x (w + r) := by
    simp [ray, Complex.real_smul, Complex.exp_add]
    ring
  rwa [he] at h

variable [Finite α]

theorem isOpen_logDomain : IsOpen (logDomain p x) :=
  (isOpen_slit p x.1).preimage (continuous_ray x)

theorem connected_logDomain : IsPathConnected (logDomain p x) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_slit p x.1) _ (mem_slit p x.1)
  have hp : 0 < ‖(x.2 : ℂ)‖ := norm_pos_iff.mpr x.2.ne_zero
  let R := Real.log (ε/‖(x.2 : ℂ)‖)
  let s := {w : ℂ | w.re < R}
  have hs : s ⊆ logDomain p x := by
    intro w hw
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, ray_sub, norm_mul, Complex.norm_exp, ← lt_div_iff₀ hp]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mp hw
  have hc : Convex ℝ s := convex_halfSpace_lt Complex.reCLM.isLinear R
  have h0 : ((R : ℂ)-1) ∈ s := by simp [s]
  refine ⟨_, hs h0, fun w hw => ?_⟩
  let a := min (R-w.re-1) 0
  have ha : w+a ∈ s := by
    change (w + (a : ℂ)).re < R
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [show a ≤ R-w.re-1 from min_le_left _ _]
  refine (((hc.isPathConnected ⟨_, h0⟩).joinedIn _ h0 _ ha).mono hs).trans ?_
  have hj : JoinedIn (Iic (0 : ℝ)) a 0 :=
    ((convex_Iic 0).isPathConnected ⟨_, le_refl _⟩).joinedIn _ (min_le_right _ _) _ (le_refl (0:ℝ))
  have h := hj.map (f := fun t => w + t) (by fun_prop)
  rw [Complex.ofReal_zero, add_zero] at h
  exact h.mono (image_subset_iff.mpr (fun _ ht => mem_logDomain_shift p x hw ht))

theorem ray_transport {a b : logDomain p x} (γ : πpath a b) :
    frame p x.1 (ray x b) b =
      poleHolonomy p .top (γ.map (rayMap p x)) * frame p x.1 (ray x a) a :=
  pole_transport p (isOpen_logDomain p x) (ray x) (fun z => Complex.exp z * x.2)
    (fun z _ => deriv_ray x z) (fun w => frame p x.1 (ray x w) w)
    (fun z hz => aug_frame p x.1 hz z)
    (fun z hz => deriv_frame p x.1 (z := ray x) (t := z) (w := id)
      hz (ray_ne x z) (deriv_ray x z) (by
      rw [ray_sub, div_self (by simp)]
      exact hasDerivAt_id z))
    (rayMap p x) (fun _ => rfl) γ

instance : Nonempty (Anchor p x) := by
  obtain ⟨w, hw⟩ := (connected_logDomain p x).nonempty
  exact ⟨Anchor.ofLog p x _ _ hw (ray_sub x w)⟩

namespace Anchor

variable {p x}

def hol (a : Anchor p x) : Words ℂ α := frame p x.1 a.z a.w

@[simp] theorem aug_hol (a : Anchor p x) : aug a.hol = 1 :=
  aug_frame p x.1 a.slit_mem _

theorem unit (a : Anchor p x) : IsUnit a.hol :=
  Series.isUnit_iff.mpr (by simp)

@[simp] theorem hol_ordinary (hx : x.1 ∈ poleDomain p) :
    (ordinary p x hx).hol = 1 := by
  simp [hol, frame_eq_gauge p x.1 hx, ordinary]

theorem exp_single (a : Anchor p x) (i) :
    Complex.exp (a.hol [i]) = ((a.z : ℂ) - p i) / Endpoint.gap x (p i) := by
  rw [hol, frame_letter p x.1 a.slit_mem]
  split
  · next hi =>
      have he := a.log_eq.resolve_left (fun h => h ⟨i, hi.symm⟩)
      rw [← hi, Endpoint.gap_eq, he, mul_div_cancel_right₀ _ x.2.ne_zero]
  · next hi =>
      rw [Endpoint.gap_ne x hi, Complex.exp_log (Complex.slitPlane_ne_zero (a.slit_mem i hi))]

theorem transport (a b : Anchor p x) :
    ∃ γ : πpath a.z b.z, b.hol = poleHolonomy p .top γ * a.hol := by
  by_cases hx : x.1 ∈ poleDomain p
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_slit p x.1)
    let t (a : Anchor p x) : slit p x.1 := ⟨a.z, a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    refine ⟨γ.map (.inclusion (slit_subset p x.1 hx)), ?_⟩
    simp only [hol, frame_eq_gauge p x.1 hx]
    exact gauge_transport p x.1 hx γ
  · have := isPathConnected_iff_pathConnectedSpace.mp (connected_logDomain p x)
    have he (a : Anchor p x) : (a.z : ℂ) = ray x a.w :=
      by rw [ray, ← a.log_eq.resolve_left hx, add_sub_cancel]
    let t (a : Anchor p x) : logDomain p x :=
      ⟨a.w, show ray x a.w ∈ slit p x.1 by rw [← he]; exact a.slit_mem⟩
    let γ : πpath (t a) (t b) := .mk (PathConnectedSpace.somePath _ _)
    simp only [hol]
    rw [he, he]
    have he' (a : Anchor p x) : a.z = rayMap p x (t a) := Subtype.ext (he a)
    rw [he', he']
    exact ⟨_, ray_transport p x γ⟩

end Anchor

end Tangent
end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Traverse
section

/-!
# Tangential holonomy on a punctured line, II: composition and shuffle

`IsTraverse p x y V`: `V` is a series of iterated integrals from endpoint `x`
to endpoint `y`, possibly tangential. Defined using log frames on the two
slit domains and ordinary paths in between (anchors). Independent of
how far one advances to reach the anchors: changing anchors amounts to
composing with ordinary paths on the two sides and gives the very same
set of series.

To get shuffle without analyzing regularized multiple integrals, we use
the freedom to change anchors and to wind as often as we please. Ordinary
holonomies satisfy shuffle. Comparing with ordinary holonomies at nearby
points `z` yields identities involving the log frames `G(z) * exp(w • R)`.
One can change `w` by any multiple of `2πi`, so these become polynomial
identities in `w`. Substitute `w = 0`, then go to the endpoint; the gauge
disappears.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Set Series Topology Filter Tangent

variable {α : Type} [Finite α]

def IsTraverse (p : α ↪ ℂ) (x y : Endpoint ℂ) (V : Words ℂ α) : Prop :=
  ∃ (a : Anchor p x) (b : Anchor p y) (γ : πpath a.z b.z),
    b.hol * V = poleHolonomy p .top γ * a.hol

namespace IsTraverse

variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {V W : Words ℂ α}

theorem at_anchors (h : IsTraverse p x y V) (a : Anchor p x) (b : Anchor p y) :
    ∃ γ : πpath a.z b.z, b.hol * V = poleHolonomy p .top γ * a.hol := by
  obtain ⟨a', b', γ, e⟩ := h
  obtain ⟨α, hα⟩ := a.transport a'
  obtain ⟨β, hβ⟩ := b'.transport b
  refine ⟨(α.trans γ).trans β, ?_⟩
  rw [hβ, mul_assoc, e, hα]
  simp [poleHolonomy, holonomy_trans, mul_assoc]

theorem aug (h : IsTraverse p x y V) : Series.aug V = 1 := by
  obtain ⟨a, b, γ, e⟩ := h
  simpa [poleHolonomy] using congrArg Series.aug e

theorem unit (h : IsTraverse p x y V) : IsUnit V :=
  Series.isUnit_iff.mpr (by simp [h.aug])

theorem mul (h : IsTraverse p y z W) (k : IsTraverse p x y V) :
    IsTraverse p x z (W * V) := by
  obtain ⟨b, c, β, e⟩ := h
  inhabit Anchor p x
  obtain ⟨α, g⟩ := k.at_anchors default b
  refine ⟨_, c, α.trans β, ?_⟩
  rw [← mul_assoc, e, mul_assoc, g]
  rw [poleHolonomy, poleHolonomy, poleHolonomy, holonomy_trans, mul_assoc]

theorem refl (p : α ↪ ℂ) (x : Endpoint ℂ) : IsTraverse p x x 1 := by
  inhabit Anchor p x
  exact ⟨default, default, .refl _, by simp [poleHolonomy]⟩

theorem inverse (h : IsTraverse p x y V) : IsTraverse p y x (Ring.inverse V) := by
  have hu := h.unit
  obtain ⟨a, b, γ, e⟩ := h
  refine ⟨b, a, γ.symm, hu.mul_right_cancel ?_⟩
  rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one, mul_assoc, e, ← mul_assoc]
  simp [poleHolonomy, ← holonomy_trans]

theorem anchors_iff (a : Anchor p x) (b : Anchor p y) :
    IsTraverse p x y V ↔
      ∃ γ : πpath a.z b.z, V = Ring.inverse b.hol * poleHolonomy p .top γ * a.hol := by
  constructor
  · intro h
    obtain ⟨γ, e⟩ := h.at_anchors a b
    exact ⟨γ, by rw [mul_assoc, ← e, ← mul_assoc, Ring.inverse_mul_cancel _ b.unit, one_mul]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨a, b, γ, by rw [← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ b.unit, one_mul]⟩

theorem ordinary_iff (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) :
    IsTraverse p x y V ↔
      ∃ γ : πpath (⟨x.1, hx⟩ : poleDomain p) ⟨y.1, hy⟩, poleHolonomy p .top γ = V := by
  rw [anchors_iff (.ordinary p x hx) (.ordinary p y hy)]
  simp only [Anchor.hol_ordinary, Ring.inverse_one, one_mul, mul_one]
  exact exists_congr (fun _ => eq_comm)

theorem exists_traverse (p : α ↪ ℂ) (x y : Endpoint ℂ) :
    ∃ V, IsTraverse p x y V := by
  inhabit Anchor p x
  inhabit Anchor p y
  exact ⟨_, (anchors_iff default default).mpr ⟨.mk (PathConnectedSpace.somePath _ _), rfl⟩⟩

theorem of_anchors (a : Anchor p x) (b : Anchor p y) (he : a.z = b.z)
    (h : b.hol * V = a.hol) : IsTraverse p x y V := by
  refine ⟨a, b, (.refl b.z : πpath b.z b.z).cast he rfl, ?_⟩
  have h1 {u v : poleDomain p} (e : u = v) :
      poleHolonomy p .top ((.refl v : πpath v v).cast e rfl) = 1 := by
    subst v; simp [poleHolonomy]
  rw [h1, one_mul, h]

theorem anchor (a : Anchor p x) (he : (a.z : ℂ) = y.1) : IsTraverse p x y a.hol :=
  of_anchors a (.ordinary p y (he ▸ a.z.property)) (Subtype.ext he) (by simp)

theorem change_direction (p : α ↪ ℂ) (x y : Endpoint ℂ) (h : x.1 = y.1)
    (d : ℂ) (he : (y.2 : ℂ) = Complex.exp d * x.2) :
    IsTraverse p x y (exp (d • residue p x.1)) := by
  inhabit Anchor p y
  let b : Anchor p y := default
  let a : Anchor p x := ⟨b.z, b.w+d, by rw [h]; exact b.slit_mem, by
    rw [h, Complex.exp_add, mul_assoc, ← he]
    exact b.log_eq⟩
  exact of_anchors a b rfl (by simp [Anchor.hol, a, h, frame_add])

theorem inertia (p : α ↪ ℂ) (x : Endpoint ℂ) (i : α) (hx : x.1 = p i) :
    IsTraverse p x x (exp (tatePeriod • X i)) := by
  rw [← residue_eq_X p x.1 i hx]
  exact change_direction _ _ _ rfl _ (by rw [tatePeriod, Complex.exp_two_pi_mul_I, one_mul])

theorem exp_single (h : IsTraverse p x y V) (i) :
    Complex.exp (V [i]) = Endpoint.gap y (p i) / Endpoint.gap x (p i) := by
  have hv := h.aug
  obtain ⟨a, b, γ, e⟩ := h
  have ee := congrArg (fun f : Words ℂ α => f [i]) e
  simp only [Series.mul_singleton, a.aug_hol, b.aug_hol, hv, poleHolonomy,
    aug_holonomy, mul_one, one_mul] at ee
  rw [holonomy_apply _ _ (by simp)] at ee
  simp only [List.map_cons, List.map_nil] at ee
  rw [eq_sub_of_add_eq ee, Complex.exp_sub, Complex.exp_add,
    exp_single_pole, a.exp_single, b.exp_single]
  have ha := sub_ne_zero.mpr (ne_pole p a.z i)
  have hb := sub_ne_zero.mpr (ne_pole p b.z i)
  have hx := Endpoint.gap_nonzero x (p i)
  have hy := Endpoint.gap_nonzero y (p i)
  field_simp

end IsTraverse

namespace IsShuffle

section
variable {β : Type*}

theorem of_poly {P : Words (Polynomial ℂ) β}
    (h : {z | IsShuffle (Series.map (Polynomial.evalRingHom z) P)}.Infinite)
    (z : ℂ) :
    IsShuffle (Series.map (Polynomial.evalRingHom z) P) := by
  have hP : IsShuffle P := by
    constructor
    · refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      simpa using ht.nil
    · intro u v
      refine Polynomial.eq_of_infinite_eval_eq _ _ (h.mono ?_)
      intro t ht
      change IsShuffle _ at ht
      let φ := Polynomial.evalRingHom t
      change φ _ = φ _
      rw [map_shuffleSum, map_mul]
      simp_rw [← map_apply]
      exact ht.shuffle u v
  have e : (Series.map (Polynomial.evalRingHom z) P).get =
      fun l => (Polynomial.evalRingHom z) (P l) :=
    funext (map_apply _ P)
  rw [e]
  exact hP.map _

theorem of_tendsto {T : Type*} {p : Filter T} [p.NeBot] {f : T → Words ℂ β} {g}
    (hf : Tendsto f p (𝓝 g)) (h : ∀ᶠ t in p, IsShuffle (f t)) :
    IsShuffle g := by
  have he := Series.tendsto_iff.mp hf
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (he []) tendsto_const_nhds
    (h.mono (fun _ ht => ht.nil)), fun u v => ?_⟩
  have hs : Tendsto (fun t => shuffleSum (f t) u v) p (𝓝 (shuffleSum g u v)) := by
    unfold shuffleSum
    induction shuffles u v with
    | nil => exact tendsto_const_nhds
    | cons a _ ih =>
      simpa only [List.map_cons, List.sum_cons] using (he a).add ih
  exact tendsto_nhds_unique_of_eventuallyEq hs ((he u).mul (he v))
    (h.mono (fun _ ht => ht.shuffle u v))

end
end IsShuffle

namespace Series

theorem tendsto_inverse_of_aug_one {β R T : Type*} {b : Bound}
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {p : Filter T} {f : T → Series R β b} {g}
    (hf : Tendsto f p (𝓝 g)) (ha : ∀ᶠ t in p, aug (f t) = 1) (hg : aug g = 1) :
    Tendsto (fun t => Ring.inverse (f t)) p (𝓝 (Ring.inverse g)) := by
  have hc : ContinuousOn (Ring.inverse : Series R β b → _) {v | aug v = 1} :=
    continuousOn_iff_continuous_domRestrict.mpr
      (continuous_inverse_of_aug_one continuous_subtype_val (fun v => v.prop))
  exact (hc g hg).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hf, ha⟩)

end Series

namespace IsTraverse

variable {p : α ↪ ℂ} {x y : Endpoint ℂ} {V : Words ℂ α}

private theorem trim_shuffle (h : IsTraverse p x y V) (z v : ℂ)
    (hz : z ∈ slit p x.1) (hv : v ∈ slit p y.1)
    (hi : {w | z-x.1 = Complex.exp w * x.2 ∧ v-y.1 = Complex.exp w * y.2}.Infinite) :
    IsShuffle (gauge p y.1 v * V * Ring.inverse (gauge p x.1 z) : Words ℂ α) := by
  let P : Words (Polynomial ℂ) α :=
    Series.map Polynomial.C (gauge p y.1 v) * expPoly (residue p y.1) *
      Series.map Polynomial.C V * expPoly (-residue p x.1) *
      Series.map Polynomial.C (Ring.inverse (gauge p x.1 z))
  have hi' : {w | IsShuffle (Series.map (Polynomial.evalRingHom w) P)}.Infinite := by
    apply hi.mono
    rintro w ⟨hx, hy⟩
    obtain ⟨γ, e⟩ := h.at_anchors (.ofLog p x z w hz hx) (.ofLog p y v w hv hy)
    change frame p y.1 v w * V = _ * frame p x.1 z w at e
    have he : Series.map (Polynomial.evalRingHom w) P = poleHolonomy p .top γ := by
      simp only [P, map_mul, eval_map_C, eval_expPoly, smul_neg]
      unfold frame at e
      rw [e]
      have hu : IsUnit (Tangent.gauge p x.1 z) :=
        Series.isUnit_iff.mpr (by rw [aug_gauge p x.1 hz]; exact isUnit_one)
      rw [← mul_assoc _ _ (exp _), mul_assoc _ (exp _) (exp _),
        ← exp_add (Commute.refl (w • residue p x.1)).neg_right, add_neg_cancel, exp_zero, mul_one,
        mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    rw [mem_ofPred, he]
    exact holonomy_shuffle ..
  simpa [P, eval_map_C] using IsShuffle.of_poly hi' 0

theorem shuffle (h : IsTraverse p x y V) : IsShuffle V := by
  let L := 𝓝[≠] (0 : ℂ)
  let z (x : Endpoint ℂ) (t : ℂ) := x.1 + t * x.2
  let g (x : Endpoint ℂ) (t : ℂ) := Tangent.gauge p x.1 (z x t)
  have hz (x) : Tendsto (z x) L (𝓝 x.1) := by
    have hc : Continuous (z x) := by unfold z; fun_prop
    simpa [z] using (hc.tendsto 0).mono_left (show L ≤ _ from nhdsWithin_le_nhds)
  have hs (x) : ∀ᶠ t in L, z x t ∈ slit p x.1 :=
    (hz x).eventually ((isOpen_slit p _).eventually_mem (mem_slit p _))
  have hg (x) : Tendsto (g x) L (𝓝 1) := by
    rw [← gauge_center p x.1]
    exact Series.tendsto_iff.mpr fun l =>
      (analytic_gauge p _ l _ (mem_slit p _)).continuousAt.tendsto.comp (hz x)
  have hf : Tendsto (fun t => g y t * V * Ring.inverse (g x t)) L (𝓝 V) := by
    simpa using ((hg y).mul_const V).mul (tendsto_inverse_of_aug_one (hg x)
      ((hs x).mono fun _ => aug_gauge p x.1) (by simp))
  apply IsShuffle.of_tendsto hf
  have ht : ∀ᶠ t in L, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hs x, hs y, ht] with t hx hy h0
  apply trim_shuffle h (z x t) (z y t) hx hy
  let d (n : ℕ) := Complex.log t + n * tatePeriod
  have hd : Function.Injective d := fun _ _ he =>
    Nat.cast_injective (mul_right_cancel₀ tatePeriod_ne_zero (add_left_cancel he))
  apply (Set.infinite_range_of_injective hd).mono
  rintro _ ⟨n, rfl⟩
  have he : Complex.exp (d n) = t := by
    unfold d
    rw [Complex.exp_add, Complex.exp_log h0, Complex.exp_nat_mul,
      tatePeriod, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  simp [z, he]

theorem antipode (h : IsTraverse p x y V) : IsTraverse p y x (Series.antipode V) :=
  h.shuffle.inverse_eq_antipode ▸ h.inverse

end IsTraverse

/-- The rational Betti structure on truncated dR words. -/
def PathRat (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) :
    Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (trunc (Bound.le_top _) '' {V | IsTraverse p x y V})

theorem IsTraverse.mem {p : α ↪ ℂ} {x y : Endpoint ℂ} {V}
    (h : IsTraverse p x y V) (n : ℕ) :
    trunc (Bound.le_top _) V ∈ PathRat p x y n :=
  Submodule.subset_span ⟨V, h, rfl⟩

namespace PathRat

variable {p : α ↪ ℂ} {x y z : Endpoint ℂ} {n : ℕ} {v : TWords ℂ α n}

theorem le_iff {W : Submodule ℚ (TWords ℂ α n)} :
    PathRat p x y n ≤ W ↔
      ∀ V, IsTraverse p x y V → trunc (Bound.le_top _) V ∈ W := by
  rw [PathRat, Submodule.span_le]
  exact Set.image_subset_iff

theorem induction {P : TWords ℂ α n → Prop}
    (traverse : ∀ V, IsTraverse p x y V → P (trunc (Bound.le_top _) V))
    (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (smul : ∀ (r : ℚ) a, P a → P (r • a))
    (hv : v ∈ PathRat p x y n) : P v := by
  let W : Submodule ℚ (TWords ℂ α n) :=
    { carrier := {a | P a}, zero_mem' := zero, add_mem' := add _ _, smul_mem' := fun _ _ h => smul _ _ h }
  exact (le_iff (W := W)).mpr traverse hv

theorem mul_mem {w : TWords ℂ α n}
    (hw : w ∈ PathRat p y z n) (hv : v ∈ PathRat p x y n) :
    w * v ∈ PathRat p x z n := by
  refine PathRat.induction (P := fun w => w * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hw
  · intro W hW
    refine PathRat.induction (P := fun v => trunc (Bound.le_top _) W * v ∈ PathRat p x z n) ?_ ?_ ?_ ?_ hv
    · intro V hV
      rw [← map_mul]
      exact (hW.mul hV).mem n
    · simp
    · intro _ _ ha hb; rw [mul_add]; exact add_mem ha hb
    · intro r _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  · simp
  · intro _ _ ha hb; rw [add_mul]; exact add_mem ha hb
  · intro r _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem one_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n) :
    (1 : TWords ℂ α n) ∈ PathRat p x x n := by
  simpa using (IsTraverse.refl p x).mem n

theorem antipode_mem (h : v ∈ PathRat p x y n) :
    antipode v ∈ PathRat p y x n := by
  refine PathRat.induction (P := fun v => antipode v ∈ PathRat p y x n) ?_ ?_ ?_ ?_ h
  · intro V hV
    rw [← trunc_antipode]
    exact hV.antipode.mem n
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha

theorem trunc_eq {m : ℕ} (h : Bound.fin n ≤ .fin m) :
    (PathRat p x y m).map ((trunc h).toLinearMap.restrictScalars ℚ) = PathRat p x y n := by
  rw [PathRat, Submodule.map_span, Set.image_image, PathRat]
  congr 2
  exact funext fun _ => trunc_trunc h (Bound.le_top _) _

theorem trunc_mem {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (hv : v ∈ PathRat p x y n) :
    trunc h v ∈ PathRat p x y m := by
  rw [← trunc_eq h]
  exact ⟨v, hv, rfl⟩

def loops (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) : Subalgebra ℚ (TWords ℂ α n) :=
  Submodule.toSubalgebra (PathRat p x x n) (one_mem p x n) (fun _ _ => mul_mem)

@[simp] theorem mem_loops : v ∈ loops p x n ↔ v ∈ PathRat p x x n := Iff.rfl

theorem log_mem (h : v ∈ PathRat p x x n) (hv : aug v = 1) :
    log v ∈ PathRat p x x n := by
  rw [Series.log, univariate_fin, pos_of_aug_one hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (sub_mem (mem_loops.mpr h) (loops p x n).one_mem) _)

theorem exp_mem (h : v ∈ PathRat p x x n) (hv : aug v = 0) :
    exp v ∈ PathRat p x x n := by
  rw [Series.exp, univariate_fin, pos_of_aug_zero hv]
  apply Submodule.sum_mem
  intro i _
  change (algebraMap ℚ ℂ _ • _) ∈ _
  rw [algebraMap_smul]
  exact (loops p x n).toSubmodule.smul_mem _ (pow_mem (mem_loops.mpr h) _)

theorem inertia_mem (p : α ↪ ℂ) (x : Endpoint ℂ) (n : ℕ) (i) (hx : x.1 = p i) :
    (tatePeriod • X i : TWords ℂ α n) ∈ PathRat p x x n := by
  have h := (IsTraverse.inertia p x i hx).mem n
  rw [trunc_exp, map_smul, trunc_X] at h
  simpa using log_mem h (by simp)

theorem inverse_mem (h : v ∈ PathRat p x y n) (hv : aug v = 1) :
    Ring.inverse v ∈ PathRat p y x n := by
  obtain ⟨W, hW⟩ := IsTraverse.exists_traverse p y x
  let w : TWords ℂ α n := trunc (Bound.le_top _) W
  have hw : w ∈ PathRat p y x n := hW.mem n
  have e : aug (w * v) = 1 := by simp [w, hv, hW.aug]
  have hu := log_mem (mul_mem hw h) e
  have hm := mul_mem (exp_mem (neg_mem hu) (by simp)) hw
  have he : exp (-log (w * v)) * w = Ring.inverse v := by
    have h1 : IsUnit v := Series.isUnit_iff.mpr (by simp [hv])
    have h2 : IsUnit (w * v) := Series.isUnit_iff.mpr (by simp [e])
    apply h1.mul_right_cancel
    rw [mul_assoc, ← inverse_exp, exp_log e, Ring.inverse_mul_cancel _ h1,
      Ring.inverse_mul_cancel _ h2]
  rwa [he] at hm

theorem ordinary (hx : x.1 ∈ poleDomain p) (hy : y.1 ∈ poleDomain p) (n) :
    PathRat p x y n = ordinaryRat p ⟨x.1, hx⟩ ⟨y.1, hy⟩ n := by
  unfold PathRat ordinaryRat
  congr 1
  ext
  simp [IsTraverse.ordinary_iff hx hy, poleHolonomy]

theorem at_anchors (a : Anchor p x) (b : Anchor p y) (n) :
    PathRat p x y n = Submodule.span ℚ (range (fun γ : πpath a.z b.z =>
      trunc (Bound.le_top _) (Ring.inverse b.hol) * poleHolonomy p (.fin n) γ *
        trunc (Bound.le_top _) a.hol)) := by
  unfold PathRat
  congr 1
  ext
  simp [IsTraverse.anchors_iff a b, poleHolonomy]

end PathRat

open MixedTate

variable [DecidableEq α]

theorem exists_pathMatrix [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    ∃ P, IsWordMatrix (PathRat p x y n) P := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (Anchor p x))
  obtain ⟨b⟩ := (inferInstance : Nonempty (Anchor p y))
  rw [PathRat.at_anchors a b n]
  exact exists_adjusted_matrix p _ _ _ _ (by simp) (by simp)

open Classical in
/-- Some triangular period matrix for the words. We prescribe the span,
not individual columns. Specification: `pathMatrix_spec`. -/
def pathMatrix (p : α ↪ ℂ) (x y : Endpoint ℂ) (n : ℕ) : TMatrix (Word α n) where
  deg w := w.val.length
  P := if h : ∃ P, IsWordMatrix (PathRat p x y n) P then h.choose.P
    else gradeUnit (fun w => w.val.length) tatePeriodUnit
  triangular := by
    split
    · next h =>
        rw [← funext h.choose_spec.deg]
        exact h.choose.triangular
    · exact TriDeg.grade tatePeriodUnit

@[simp] theorem pathMatrix_deg (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) (w) :
    (pathMatrix p x y n).deg w = w.val.length := rfl

theorem pathMatrix_spec [FreeLine] (p : α ↪ ℂ) (x y : Endpoint ℂ) (n) :
    IsWordMatrix (PathRat p x y n) (pathMatrix p x y n) := by
  have h := exists_pathMatrix p x y n
  have he : pathMatrix p x y n = h.choose := by
    exact TMatrix.ext (funext h.choose_spec.deg).symm (dite_eq_left h)
  rw [he]
  exact h.choose_spec

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.Lcm
section

/-!
# Common denominators of low weights

The product of lcm layers `denom m k` captures possible denominators arising by
dividing by positive integers of sum ≤ `m` and count ≤ `k`, or products of up to
`k` distinct positive integers ≤ `m`. It costs only `O(m log(k+1))` bits.

Used e.g. in p-adic logarithm moves with potentially large fixed nilpotence index.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Finset Chebyshev
open Nat (lcmUpto lcmUpto_pos factorization_lcmUpto)

/-- Product of least-common-multiple layers. -/
def denom (m k : ℕ) : ℕ := ∏ i ∈ range k, lcmUpto (m / (i+1))

namespace denom

variable {m k n l : ℕ}

theorem pos (m k : ℕ) : 0 < denom m k := prod_pos fun _ _ => lcmUpto_pos _

@[simp] theorem ne_zero (m k : ℕ) : denom m k ≠ 0 := (pos m k).ne'
@[simp] theorem zero (m : ℕ) : denom m 0 = 1 := prod_range_zero _
@[simp] theorem one (m : ℕ) : denom m 1 = lcmUpto m := by simp [denom]
theorem succ (m k : ℕ) : denom m (k+1) = denom m k * lcmUpto (m / (k+1)) :=
  prod_range_succ _ _

theorem log_bound (m k : ℕ) :
    Real.log (denom m k) ≤ 7 * m * (1 + Real.log k) := by
  rw [denom, Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (lcmUpto_pos _).ne')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (by positivity :
    0 ≤ 7 * (m:ℝ)))
  rw [harmonic, Rat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← psi_eq_log_lcmUpto, Rat.cast_inv, Rat.cast_natCast, mul_assoc, ← div_eq_mul_inv]
  refine (psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_
  refine mul_le_mul ?_ Nat.cast_div_le (by positivity) (by norm_num)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

private theorem layerSum {ι : Type*} {s : Finset ι} {f : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≤ M) :
    ∑ i ∈ s, f i = ∑ b ∈ range M, #{i ∈ s | b < f i} := by
  trans ∑ b ∈ range M, ∑ i ∈ s, if b < f i then 1 else 0
  swap; · simp
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have : {b ∈ range M | b < f i} = range (f i) := by
    ext; simp; specialize h i hi; omega
  simp [sum_boole, this]

theorem factorization (k : ℕ) {M p : ℕ} (h : m ≤ M) (hp : p.Prime) :
    (denom m k).factorization p =
      ∑ b ∈ range M, min k (m / p^(b+1)) := by
  rw [denom, Nat.factorization_prod (fun _ _ => (lcmUpto_pos _).ne'), Finsupp.finsetSum_apply]
  simp_rw [factorization_lcmUpto _ hp]
  rw [layerSum (M := M) (fun _ _ =>
    (Nat.log_le_self _ _).trans ((Nat.div_le_self _ _).trans h))]
  refine sum_congr rfl fun b _ => ?_
  have hs (x : ℕ) : b < Nat.log p x ↔ p^(b+1) ≤ x := by
    obtain rfl | hx := eq_or_ne x 0
    · simp [hp.ne_zero]
    · exact Nat.le_log_iff_pow_le hp.one_lt hx
  have : {i ∈ range k | b < Nat.log p (m/(i+1))} = range (min k (m/p^(b+1))) := by
    have hz := hp.pos
    ext i
    simp only [mem_filter, mem_range, hs, lt_min_iff]
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm,
      ← Nat.le_div_iff_mul_le (by positivity)]
    rfl
  rw [this, card_range]

theorem dvd_mono (hm : m ≤ n) (hk : k ≤ l) : denom m k ∣ denom n l := by
  refine (Nat.factorization_prime_le_iff_dvd (ne_zero _ _) (ne_zero _ _)).mp fun p hp => ?_
  rw [factorization _ hm hp, factorization _ le_rfl hp]
  gcongr

theorem mul_dvd_add (m k n l : ℕ) :
    denom m k * denom n l ∣ denom (m+n) (k+l) := by
  refine (Nat.factorization_prime_le_iff_dvd (mul_ne_zero (ne_zero _ _) (ne_zero _ _))
    (ne_zero _ _)).mp fun p hp => ?_
  rw [Nat.factorization_mul (ne_zero _ _) (ne_zero _ _), Finsupp.add_apply,
    factorization _ (Nat.le_add_right m n) hp, factorization _ (Nat.le_add_left n m) hp,
    factorization _ le_rfl hp, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have : m / p^(b+1) + n / p^(b+1) ≤ (m + n) / p^(b+1) := Nat.div_add_div_le_add_div
  omega

theorem dvd_self (hm : 0 < m) : m ∣ denom m 1 := by
  rw [one, Nat.lcmUpto]
  exact dvd_lcm (f := id) (mem_Icc.mpr ⟨hm,le_rfl⟩)

theorem prod_dvd {ι : Type*} {s : Finset ι} {f : ι → ℕ} (h : ∀ i ∈ s, 0 < f i)
    (hm : ∑ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  classical
  refine dvd_trans ?_ (dvd_mono hm hk)
  clear hm hk
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [forall_mem_insert] at h
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, add_comm #s]
    exact (mul_dvd_mul (dvd_self h.1) (ih h.2)).trans (mul_dvd_add _ _ _ _)

theorem prod_dvd_of_injOn {ι : Type*} {s : Finset ι} {f : ι → ℕ} (hinj : Set.InjOn f s)
    (h : ∀ i ∈ s, 0 < f i) (hm : ∀ i ∈ s, f i ≤ m) (hk : #s ≤ k) :
    ∏ i ∈ s, f i ∣ denom m k := by
  have hz := fun i hi => (h i hi).ne'
  refine (Nat.factorization_prime_le_iff_dvd (prod_ne_zero_iff.mpr hz) (ne_zero _ _)).mp
    fun p hp => ?_
  rw [Nat.factorization_prod hz, Finsupp.finsetSum_apply, factorization _ le_rfl hp,
    layerSum (fun i hi => (Nat.factorization_lt p (hz i hi)).le.trans (hm i hi))]
  refine sum_le_sum fun b _ => le_min ((card_filter_le _ _).trans hk) ?_
  refine le_trans (b := #(Icc 1 (m/p^(b+1)))) ?_ (by simp)
  refine card_le_card_of_injOn (fun i => f i / p^(b+1)) ?_ ?_
  · intro i hi
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    replace hd := (hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h i hi) hd) (pow_pos hp.pos _),
      Nat.div_le_div_right (hm i hi)⟩
  · intro i hi j hj eq
    obtain ⟨hi, hd⟩ := mem_filter.mp hi
    obtain ⟨hj, he⟩ := mem_filter.mp hj
    apply hinj hi hj
    simpa only [Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz i hi)).mpr hd),
      Nat.div_mul_cancel ((hp.pow_dvd_iff_le_factorization (hz j hj)).mpr he)] using
      congrArg (· * p^(b+1)) eq

end denom
end OAI.NumberTheory.Transcendence.Arith

end
end

-- OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom
section

/-!
# Integral control of binomial jets

For rational `a` with denominator `n`, ordinary `choose a j` has denominator dividing
`n^(2j)`, via Vandermonde. A Taylor coefficient of degree `h` introduces additionally
only `Arith.denom j h`, the product of the first `h` lcm layers. This is crucial
for heights in the torus logarithm moves: we cannot afford either factorial costs
or the `h`th power of an lcm.
-/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

open OAI.NumberTheory.Transcendence.Arith Finset Polynomial

variable {K : Type*} [Field K] [CharZero K]

variable {R : Type*} [CommRing R]

/-- `x` has denominator dividing `n` with respect to a subring. -/
def Cleared (S : Subring R) (n : ℕ) (x : R) : Prop := n * x ∈ S

namespace Cleared

variable {S : Subring R} {n m : ℕ} {x y : R}

theorem of_mem (h : x ∈ S) : Cleared S n x := S.mul_mem (natCast_mem _ _) h

theorem one_iff : Cleared S 1 x ↔ x ∈ S := by simp [Cleared]

theorem zero : Cleared S n 0 := of_mem (S.zero_mem)

theorem mono (h : Cleared S n x) (e : n ∣ m) : Cleared S m x := by
  obtain ⟨d,rfl⟩ := e
  unfold Cleared
  rw [mul_comm n, Nat.cast_mul, mul_assoc]
  exact S.mul_mem (natCast_mem _ _) h

theorem mul (hx : Cleared S n x) (hy : Cleared S m y) : Cleared S (n*m) (x*y) := by
  unfold Cleared
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact S.mul_mem hx hy

theorem mul_mem (hx : Cleared S n x) (hy : y ∈ S) : Cleared S n (x*y) := by
  simpa using hx.mul (one_iff.mpr hy)

theorem add (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x+y) := by
  unfold Cleared; rw [mul_add]; exact S.add_mem hx hy

theorem sub (hx : Cleared S n x) (hy : Cleared S n y) : Cleared S n (x-y) := by
  unfold Cleared; rw [mul_sub]; exact S.sub_mem hx hy

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, Cleared S n (f i)) :
    Cleared S n (∑ i ∈ s, f i) := by
  unfold Cleared; rw [mul_sum]; exact S.sum_mem h

theorem absorb (h : Cleared S n (m * x)) : Cleared S (n*m) x := by
  unfold Cleared; rw [Nat.cast_mul, mul_assoc]; exact h

theorem mem_bot (h : Cleared (⊥ : Subring R) n x) : ∃ z : ℤ, n * x = z := by
  obtain ⟨z,hz⟩ := Subring.mem_bot.mp h
  exact ⟨z,hz.symm⟩

end Cleared

theorem choose_intCast_mem [BinomialRing R] (S : Subring R) (c : ℤ) (j : ℕ) :
    Ring.choose (c : R) j ∈ S := by
  change Ring.choose (Int.castRingHom R c) j ∈ S
  rw [← Ring.map_choose]
  exact intCast_mem S _

theorem choose_cleared' [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j-1)) (Ring.choose a j) := by
  induction j using Nat.strong_induction_on generalizing a with
  | ind j ih =>
  cases j with
  | zero =>
    rw [Ring.choose_zero_right]
    exact .of_mem (S.one_mem)
  | succ j =>
    have add (k : ℕ) : Cleared S (n ^ (2*j))
        (Ring.choose (a * k) (j+1) - k * Ring.choose a (j+1)) := by
      induction k with
      | zero =>
        rw [Nat.cast_zero, mul_zero, Ring.choose_zero_succ, zero_mul, sub_zero]
        exact .zero
      | succ k hk =>
        rw [Nat.cast_succ, mul_add, mul_one, Ring.add_choose_eq _ (.all ..),
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ, sum_range_succ']
        simp only [Nat.sub_self, tsub_zero, Ring.choose_zero_right, one_mul, mul_one]
        rw [add_mul, one_mul, add_right_comm _ (Ring.choose a (j+1)), add_sub_add_right_eq_sub, add_sub_assoc]
        refine Cleared.add (.sum fun i hi => ?_) hk
        rw [mem_range] at hi
        exact ((ih _ (by omega) (ha.mul_mem (natCast_mem _ _))).mul
          (ih _ (by omega) ha)).mono (by rw [← pow_add]; apply pow_dvd_pow; omega)
    obtain ⟨z,hz⟩ := ha.mem_bot
    specialize add n
    rw [mul_comm a, hz] at add
    have h := (Cleared.of_mem (choose_intCast_mem S z (j+1))).sub add
    rw [sub_sub_cancel] at h
    rw [show 2*(j+1)-1=2*j+1 by omega, pow_succ]
    exact h.absorb

theorem choose_cleared [BinomialRing R] (S : Subring R) {a : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (j : ℕ) : Cleared S (n ^ (2*j)) (Ring.choose a j) :=
  (choose_cleared' S ha j).mono (pow_dvd_pow _ (by omega))

theorem denom_succ_dvd (m k : ℕ) :
    denom m k * (m+1) ∣ denom (m+1) (k+1) := by
  have hz : m+1 ≠ 0 := Nat.succ_ne_zero m
  refine (Nat.factorization_prime_le_iff_dvd
    (mul_ne_zero (denom.ne_zero _ _) hz) (denom.ne_zero _ _)).mp fun p hp => ?_
  have hcnt : ∑ b ∈ range (m+1), (if p^(b+1) ∣ m+1 then 1 else 0) = (m+1).factorization p := by
    have : {b ∈ range (m+1) | p^(b+1) ∣ m+1} = range ((m+1).factorization p) := by
      ext
      rw [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hz, mem_range]
      have := Nat.factorization_lt p hz
      omega
    rw [sum_boole, this, card_range, Nat.cast_id]
  rw [Nat.factorization_mul (denom.ne_zero _ _) hz, Finsupp.add_apply,
    denom.factorization _ (Nat.le_succ m) hp, denom.factorization _ le_rfl hp,
    ← hcnt, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [Nat.succ_div]
  split <;> omega

theorem succ_mul_choose [BinomialRing R] (r : R) (j : ℕ) :
    ((j+1:ℕ) : R) * Ring.choose r (j+1) = Ring.choose r j * (r-j) := by
  simpa using Ring.choose_smul_choose r (Nat.le_succ j)

theorem coeff_choose_sub_one [BinomialRing R] [BinomialRing R[X]] {S : Subring R} {b : R}
    (hb : b ∈ S) (j h : ℕ) :
    Cleared S (denom j h) ((Ring.choose (X * C b - 1) j).coeff h) := by
  induction j generalizing h with
  | zero =>
    rw [Ring.choose_zero_right, coeff_one]
    split
    · exact .of_mem S.one_mem
    · exact .zero
  | succ j ih =>
    set p := X * C b - 1
    have heq : (↑(j+1:ℕ) : R[X]) * (Ring.choose p (j+1) + Ring.choose p j) =
        Ring.choose p j * X * C b := by
      rw [mul_add, succ_mul_choose, Nat.cast_add, Nat.cast_one]
      unfold p
      ring
    rw [← map_natCast (C (R := R))] at heq
    replace heq := congrArg (fun q => q.coeff h) heq
    rw [coeff_C_mul, coeff_add, coeff_mul_C] at heq
    suffices cur : Cleared S (denom (j+1) h)
        ((Ring.choose p (j+1)).coeff h + (Ring.choose p j).coeff h) by
      have := cur.sub ((ih h).mono (denom.dvd_mono (by omega) le_rfl))
      rwa [add_sub_cancel_right] at this
    cases h with
    | zero =>
      rw [← constantCoeff_apply, ← constantCoeff_apply, ← map_add, add_comm _ (Ring.choose p j), ← Ring.choose_succ_succ, Ring.map_choose]
      have : constantCoeff (p + 1) = 0 := by simp [p]
      rw [this, Ring.choose_zero_succ]
      exact .zero
    | succ h =>
      refine Cleared.mono (Cleared.absorb ?_) (denom_succ_dvd j h)
      rw [heq, coeff_mul_X]
      exact (ih h).mul_mem hb

theorem coeff_choose_cleared [BinomialRing R] [BinomialRing R[X]]
    {S : Subring R} {a b : R} {n : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (j h : ℕ) :
    Cleared S (n^(2*j) * denom j h) ((Ring.choose (C a + X * C b) j).coeff h) := by
  rw [show C a + X * C b = C (a+1) + (X * C b - 1) by rw [map_add, map_one]; ring,
    Ring.add_choose_eq _ (.all ..), finsetSum_coeff]
  refine Cleared.sum fun ij hij => ?_
  rw [← Ring.map_choose, coeff_C_mul]
  have := mem_antidiagonal.mp hij
  refine ((choose_cleared S (ha.add (.of_mem (one_mem _))) ij.1).mul
    (coeff_choose_sub_one hb ij.2 h)).mono ?_
  exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl)

/-- Common denominator for a degree-`j` binomial's coefficients through order `h`. -/
def binDen (n j h : ℕ) : ℕ := n^(2*j) * denom j h

theorem binDen.pos {n : ℕ} (hn : 0 < n) (j h : ℕ) : 0 < binDen n j h :=
  mul_pos (pow_pos hn _) (denom.pos ..)

theorem binDen.mono {n j h j' h' : ℕ} (hj : j ≤ j') (hh : h ≤ h') :
    binDen n j h ∣ binDen n j' h' :=
  mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono hj hh)

def ClearsJet (S : Subring R) (r d : ℕ) (p : R[X]) : Prop :=
  ∀ h, h < r → Cleared S d (p.coeff h)

namespace ClearsJet
variable {S : Subring R} {p q : R[X]} {r d e : ℕ}

theorem mono (hp : ClearsJet S r d p) (h : d ∣ e) :
    ClearsJet S r e p :=
  fun i hi => (hp i hi).mono h

theorem mul (hp : ClearsJet S r d p) (hq : ClearsJet S r e q) :
    ClearsJet S r (d*e) (p*q) := by
  intro h hh
  rw [coeff_mul]
  refine Cleared.sum fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  exact (hp _ (by omega)).mul (hq _ (by omega))

theorem sum {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (h : ∀ i ∈ s, ClearsJet S r d (f i)) :
    ClearsJet S r d (∑ i ∈ s, f i) := by
  intro j hj
  rw [finsetSum_coeff]
  exact Cleared.sum fun i hi => h i hi j hj

theorem C_mul {x : R} (hx : Cleared S d x) (hp : ClearsJet S r e p) :
    ClearsJet S r (d*e) (C x * p) := by
  intro h hh
  rw [coeff_C_mul]
  exact hx.mul (hp h hh)

theorem C_mul_mem {x : R} (hx : x ∈ S) (hp : ClearsJet S r e p) :
    ClearsJet S r e (C x * p) := by
  simpa only [one_mul] using hp.C_mul (Cleared.one_iff.mpr hx)

theorem choose [BinomialRing R] [BinomialRing R[X]]
    {a b : R} {n m j : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) (hj : j ≤ m) :
    ClearsJet S r (binDen n m r) (Ring.choose (C a + X * C b) j) :=
  fun h hh => (coeff_choose_cleared ha hb j h).mono (binDen.mono hj hh.le)
end ClearsJet

/-! ## The cardinal polynomials -/

variable {m : ℕ}

section
variable [BinomialRing R]

/-- The Lagrange cardinal polynomial on nodes `0..m-1`. -/
noncomputable def cardinal (i : Fin m) (x : R) : R :=
  Ring.choose x i * Ring.choose ((↑(m-1 : ℕ) : R) - x) (m-1-i)

theorem map_cardinal {R' F : Type*} [CommRing R'] [BinomialRing R']
    [FunLike F R R'] [RingHomClass F R R']
    (f : F) (i : Fin m) (x : R) : f (cardinal i x) = cardinal i (f x) := by
  rw [cardinal, cardinal, map_mul, Ring.map_choose, Ring.map_choose, map_sub, map_natCast]

theorem cardinal_fin (i j : Fin m) :
    cardinal i (j.val : R) = if i = j then (1 : R) else 0 := by
  rw [cardinal, ← Nat.cast_sub (by omega), Ring.choose_natCast, Ring.choose_natCast]
  split
  next h => simp [h]
  next h =>
    obtain lt|lt := lt_or_gt_of_ne h
    · rw [Nat.choose_eq_zero_of_lt (show m-1-j < m-1-i by omega), Nat.cast_zero, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (show j.val < i.val by omega), Nat.cast_zero, zero_mul]

variable [BinomialRing R[X]]

theorem ClearsJet.cardinal {S : Subring R} {a b : R} {n r : ℕ}
    (ha : Cleared ⊥ n a) (hb : b ∈ S) (i : Fin m) :
    ClearsJet S r (binDen n m r ^ 2) (cardinal i (C a + X * C b)) := by
  rw [sq, Torus.cardinal,
    show ↑(m-1 : ℕ) - (C a + X * C b) =
      C (↑(m-1 : ℕ) - a) + X * C (-b) by simp only [map_sub, map_natCast, map_neg]; ring]
  exact (ClearsJet.choose ha hb i.isLt.le).mul (.choose
    ((Cleared.of_mem (natCast_mem _ _)).sub ha) (S.neg_mem hb) (by omega))

end

noncomputable section

/-- Interpolate values at integer nodes. -/
def interp (p : Fin m → K) : K[X] :=
  ∑ i, C (p i) * cardinal i X

theorem eval_cardinal (i : Fin m) (x : K) (p : K[X]) :
    (cardinal i p).eval x = cardinal i (p.eval x) :=
  map_cardinal (evalRingHom x) i p

theorem comp_cardinal (i : Fin m) (p q : K[X]) :
    (cardinal i p).comp q = cardinal i (p.comp q) :=
  map_cardinal (compRingHom q) i p

variable {L : Type*} [Field L] [CharZero L]

theorem polyMap_cardinal (i : Fin m) (p : K[X]) (f : K →+* L) :
    (cardinal i p).map f = cardinal i (p.map f) :=
  map_cardinal (mapRingHom f) i p

theorem interp_eval (p : Fin m → K) (x : K) :
    (interp p).eval x = ∑ i, p i * cardinal i x := by
  simp only [interp, eval_finsetSum, eval_mul, eval_C, eval_cardinal, eval_X]

theorem interp_comp (p : Fin m → K) (q : K[X]) :
    (interp p).comp q = ∑ i, C (p i) * cardinal i q := by
  simp only [interp, Polynomial.sum_comp, mul_comp, C_comp, comp_cardinal, X_comp]

theorem interp_map (p : Fin m → K) (f : K →+* L) :
    (interp p).map f = interp (fun i => f (p i)) := by
  simp only [interp, Polynomial.map_sum, Polynomial.map_mul, map_C, polyMap_cardinal, map_X]

theorem interp_eval_fin (p : Fin m → K) (i : Fin m) :
    (interp p).eval (i.val : K) = p i := by
  simp [interp_eval, cardinal_fin]

theorem natDegree_choose {q : K[X]} (hq : q.natDegree ≤ 1) (j : ℕ) :
    (Ring.choose q j).natDegree ≤ j := by
  induction j with
  | zero => rw [Ring.choose_zero_right, natDegree_one]
  | succ j ih =>
    have hu : IsUnit (↑(j+1:ℕ) : K) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
    rw [← natDegree_C_mul_of_isUnit hu, map_natCast, succ_mul_choose]
    exact natDegree_mul_le.trans (Nat.add_le_add ih
      ((natDegree_sub_le ..).trans (max_le hq (by simp))))

theorem natDegree_cardinal (i : Fin m) {q : K[X]} (hq : q.natDegree ≤ 1) :
    (cardinal i q).natDegree ≤ m-1 :=
  natDegree_mul_le.trans ((Nat.add_le_add (natDegree_choose hq _)
    (natDegree_choose ((natDegree_sub_le ..).trans (max_le (by simp) hq)) _)).trans (by omega))

theorem natDegree_interp (hm : 0 < m) (p : Fin m → K) :
    (interp p).natDegree < m := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (natDegree_C_mul_le ..).trans (natDegree_cardinal i (le_of_eq natDegree_X)))) ?_
  omega

theorem interp_eq {q : K[X]} (hq : q.natDegree < m) :
    interp (fun i : Fin m => q.eval (i.val : K)) = q := by
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin m => (i.val : K))
    (fun i j h => Fin.ext (Nat.cast_injective h))
    (fun i => interp_eval_fin ..) ?_
  rw [Fintype.card_fin]
  exact max_lt (natDegree_interp (by omega) _) hq

theorem cardinal_add (i : Fin m) (x y : K) :
    cardinal i (x+y) = ∑ j : Fin m, cardinal i (x+j.val) * cardinal j y := by
  have := i.isLt
  have deg : (cardinal i (C x + X)).natDegree < m :=
    (natDegree_cardinal i ((natDegree_add_le ..).trans (by simp))).trans_lt (by omega)
  simpa only [interp_eval, eval_cardinal, eval_add, eval_C, eval_X] using
    congrArg (eval y) (interp_eq deg).symm

theorem ClearsJet.interp {S : Subring K} {p : Fin m → K} (hp : ∀ i, p i ∈ S)
    {a b : K} {n r : ℕ} (ha : Cleared ⊥ n a) (hb : b ∈ S) :
    ClearsJet S r (binDen n m r ^ 2) ((interp p).comp (C a + X * C b)) := by
  rw [interp_comp]
  exact .sum fun i _ => ClearsJet.C_mul_mem (hp i) (.cardinal ha hb i)

end

/-! ## Archimedean bounds -/

theorem norm_choose (x : ℂ) (j : ℕ) :
    ‖Ring.choose x j‖ ≤ Real.exp (‖x‖ + j) := by
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity) j)
  rw [le_div_iff₀' (by positivity)]
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (↑(j+1:ℕ) : ℝ) * ‖Ring.choose x (j+1)‖ =
        ‖Ring.choose x j‖ * ‖x-j‖ := by
      rw [← Complex.norm_natCast, ← norm_mul, succ_mul_choose, norm_mul]
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm _ (j.factorial : ℝ), mul_assoc, h,
      ← mul_assoc, pow_succ]
    have hx : ‖x-j‖ ≤ ‖x‖ + j := by simpa using norm_sub_le x (j:ℂ)
    exact (mul_le_mul ih hx (by positivity) (by positivity)).trans (by gcongr <;> omega)

theorem norm_cardinal (i : Fin m) (x : ℂ) :
    ‖cardinal i x‖ ≤ Real.exp (2 * (‖x‖ + m)) := by
  rw [cardinal, norm_mul]
  refine (mul_le_mul (norm_choose ..) (norm_choose ..) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := norm_sub_le (↑(m-1 : ℕ) : ℂ) x
  rw [Complex.norm_natCast] at h
  rw [Nat.cast_sub (show i.val ≤ m-1 by omega)]
  have : (↑(m-1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le ..
  linarith

theorem norm_interp_eval {p : Fin m → ℂ} {a : ℝ} (h : ∀ i, ‖p i‖ ≤ Real.exp a)
    (x : ℂ) :
    ‖(interp p).eval x‖ ≤ Real.exp (m + (a + 2 * (‖x‖ + m))) := by
  rw [interp_eval, Real.exp_add, Real.exp_add]
  refine (norm_sum_le_of_le _ (fun i _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i) (norm_cardinal ..) (by positivity) (by positivity)))).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (by linarith)) (by positivity)

theorem binDen.log_le {n : ℕ} (hn : 0 < n) (j h : ℕ) :
    Real.log (binDen n j h) ≤ 2 * j * Real.log n + 7 * j * (1 + Real.log h) := by
  rw [binDen, Nat.cast_mul, Real.log_mul (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero _ _)), Nat.cast_pow,
    Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  gcongr
  exact denom.log_bound ..

end OAI.NumberTheory.Transcendence.PadicLogarithms.Torus

end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHol
section

/-!
# Formal holonomy

The formal solution `H` of

`dH/dz = (∑_a e_a ω_a) H,    H(0)=1`

for given Taylor expansions `ω_a`: by repeated integration of formal series,
one word at a time. Leftmost letter is outermost integration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.FormalHol
open PowerSeries

variable {K L α : Type*} [Field K] [Field L]

/-- Primitive with vanishing constant term. -/
def prim (f : K⟦X⟧) : K⟦X⟧ :=
  mk fun
    | 0 => 0
    | n+1 => coeff n f / (n+1)

lemma constantCoeff_prim (f : K⟦X⟧) : constantCoeff (prim f) = 0 := by
  simp [prim]

lemma coeff_succ_prim (f : K⟦X⟧) (n : ℕ) : coeff (n+1) (prim f) = coeff n f / (n+1) :=
  coeff_mk ..

lemma derivative_prim [CharZero K] (f : K⟦X⟧) : PowerSeries.derivative (prim f) = f := by
  ext n; rw [coeff_derivative, coeff_succ_prim, div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

lemma map_prim (φ : K →+* L) (f : K⟦X⟧) : map φ (prim f) = prim (map φ f) := by
  ext (_|n) <;> simp [coeff_succ_prim, constantCoeff_prim, coeff_map]

/-- Individual word. -/
def word (ω : α → K⟦X⟧) : List α → K⟦X⟧
  | [] => 1
  | a :: l => prim (ω a * word ω l)

/-- Formal holonomy at word cutoff `n`. -/
def frame (n : ℕ) (ω : α → K⟦X⟧) : TWords K⟦X⟧ α n := Series.of (word ω)

variable (n : ℕ) (ω : α → K⟦X⟧)

lemma map_word (φ : K →+* L) (l) :
    map φ (word ω l) = word (map φ ∘ ω) l := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp [word, map_prim, ih]

lemma map_frame (φ : K →+* L) :
    Series.map (map φ) (frame n ω) = frame n (map φ ∘ ω) := by
  apply Series.ext; intro l hl
  simp [frame, Series.of_apply _ hl, map_word]

lemma frame_apply {l : List α} (h : l.length ≤ n) : frame n ω l = word ω l :=
  Series.of_apply _ h

lemma frame_nil : frame n ω [] = 1 := by
  simp [frame, word]

lemma aug_frame : Series.aug (frame n ω) = 1 := frame_nil n ω

lemma frame_cons (a) {l : List α} (h : l.length < n) :
    frame n ω (a::l) = prim (ω a * frame n ω l) := by
  rw [frame_apply _ _ h, frame_apply _ _ h.le, word]

lemma constantCoeff_frame :
    Series.map constantCoeff (frame n ω) = 1 := by
  apply Series.ext; intro l hl
  rw [Series.map_apply, Series.one_apply, frame_apply _ _ hl]
  cases l <;> simp [word, constantCoeff_prim]

variable {n}

structure Flat (H : TWords K⟦X⟧ α n) : Prop where
  deriv_nil : PowerSeries.derivative (H []) = 0
  deriv_cons (a) (l : List α) (hl : l.length < n) :
    PowerSeries.derivative (H (a :: l)) = ω a * H l

lemma flat_frame [CharZero K] : Flat ω (frame n ω) where
  deriv_nil := by simp [frame_nil]
  deriv_cons _ _ hl := by rw [frame_cons _ _ _ hl, derivative_prim]

variable {ω} {H H' : TWords K⟦X⟧ α n}

lemma Flat.mul_right (h : Flat ω H) (v : TWords K α n) :
    Flat ω (H * Series.map C v) where
  deriv_nil := by simp [Derivation.leibniz, h.deriv_nil]
  deriv_cons a l hl := by
    rw [Series.mul_apply H _ (l := a :: l) hl, Series.sum_splits_cons,
      Series.mul_apply H _ hl.le, Finset.mul_sum]
    simp only [Series.map_apply, map_add, map_sum, Derivation.leibniz, h.deriv_nil,
      derivative_C, smul_eq_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have := Series.split_lengths hp
    rw [h.deriv_cons _ _ (by omega), mul_comm, mul_assoc]

variable [CharZero K]

lemma Flat.unique (h : Flat ω H) (h' : Flat ω H')
    (h₀ : Series.map constantCoeff H = Series.map constantCoeff H') :
    H = H' := by
  have hc l : constantCoeff (H l) = constantCoeff (H' l) := by
    simpa using congrArg (fun f => Series.get f l) h₀
  apply Series.ext
  intro l hl
  induction l with
  | nil => exact derivative.ext (h.deriv_nil.trans h'.deriv_nil.symm) (hc _)
  | cons a l ih =>
    change l.length < n at hl
    refine derivative.ext ?_ (hc _)
    rw [h.deriv_cons _ _ hl, h'.deriv_cons _ _ hl, ih hl.le]

lemma Flat.eq_frame (h : Flat ω H)
    (h₀ : Series.map constantCoeff H = 1) : H = frame n ω :=
  h.unique (flat_frame _) (h₀.trans (constantCoeff_frame ..).symm)

lemma Flat.factor (h : Flat ω H) :
    H = frame n ω * Series.map C (Series.map constantCoeff H) := by
  refine h.unique ((flat_frame _).mul_right _) ?_
  rw [map_mul, constantCoeff_frame, one_mul]
  apply Series.ext; intro l hl
  simp

end OAI.NumberTheory.Transcendence.Curves.FormalHol

end
end
end

-- OAI.NumberTheory.Transcendence.Arith.AlgHeight.PowerSeries
section

/-!
# Height of polynomial expressions in power series

If a family of power series has joint affine height through degree n at most
A + Bn, applying integer polynomials of degree d costs (apart from archimedean
overheads) dA + Bn times the appropriate harmonic factor on the second term:
instead of d separate charges for a full through-degree-n list, sort the
orders of the participating coefficients. Their sum is at most n.

Includes local and global versions.
-/

section
noncomputable section

open Finset

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open scoped MvPolynomialNorm

variable {ι κ K : Type*}

/-- If the orders sum to at most n, they can be arranged so that the i-th is
at most floor(n/i), counting from 1. -/
lemma exists_sorted_orders [Fintype ι] {n : ℕ} (f : ι → ℕ) (h : ∑ i, f i ≤ n) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, ∀ i, f (e i) ≤ n / (i.val + 1) := by
  let a := (Fintype.equivFin ι).symm
  let g := OrderDual.toDual ∘ f ∘ a
  let e := (Tuple.sort g).trans a
  have he : Antitone (f ∘ e) := Tuple.monotone_sort g
  refine ⟨e, fun i => (Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    _ = ∑ _j ∈ Iic i, f (e i) := by simp [mul_comm]
    _ ≤ ∑ j ∈ Iic i, f (e j) := sum_le_sum fun _ hj => he (mem_Iic.mp hj)
    _ ≤ ∑ j, f (e j) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ n := (e.sum_comp f).trans_le h

namespace Emb

variable [Field K] (v : Emb K)

lemma abv_sum_intCast_mul_le {s : Finset ι} {c : ι → ℤ} {x : ι → K} {a b : ℝ}
    (hb : ∑ i ∈ s, ‖c i‖ ≤ exp b)
    (h : ∀ i ∈ s, v.abv (x i) ≤ exp a) :
    v.abv (∑ i ∈ s, (c i : K) * x i) ≤ exp (v.arch b + a) := by
  by_cases hv : v.base = none
  · rw [arch, ite_eq_left hv, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (exp_nonneg _))
    rw [sum_mul]
    refine (v.abv.sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [map_mul, v.abv_intCast_of_base hv]
    exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)
  · have ha : v.arch b = v.arch (log s.card) := by simp [arch, hv]
    rw [ha]
    refine v.abv_sum_le fun i hi => ?_
    rw [map_mul]
    have hint : v.abv (c i : K) ≤ 1 :=
      (v.isNonarchimedean hv).apply_intCast_le_one (map_zero_le v.abv 1)
        (map_one v.abv) (by simp)
    exact (mul_le_of_le_one_left (v.abv.nonneg _) hint).trans (h i hi)

variable {d n : ℕ} {b : ℕ → ℝ} {B : ℝ}

/-- Cost of a d-factor product with individual grades summing to at most n. -/
lemma abv_gradedProd_le [Fintype ι] {x : ι → K} (f : ι → ℕ)
    (hd : Fintype.card ι ≤ d) (hf : ∑ i, f i ≤ n)
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i, f i ≤ n / (k+1) → v.abv (x i) ≤ exp (b k + B * f i)) :
    v.abv (∏ i, x i) ≤ exp ((∑ k ∈ range d, b k) + B * (∑ i, f i : ℕ)) := by
  obtain ⟨e, he⟩ := exists_sorted_orders f hf
  rw [← e.prod_comp x]
  calc
    _ ≤ exp (∑ k : Fin (Fintype.card ι), (b k.val + B * f (e k))) :=
      v.abv_prod_le fun k _ => hx _ (k.isLt.trans_le hd) _ (he k)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, e.sum_comp, Fin.sum_univ_eq_sum_range]
      exact exp_le_exp.mpr (add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono hd)
        fun k hk _ => hb k (mem_range.mp hk)) le_rfl)

lemma abv_coeff_prod_le [Fintype ι] {x : ι → PowerSeries K}
    (hd : Fintype.card ι ≤ d) (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (∏ i, x i)) ≤
      exp (v.arch (d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  classical
  rw [PowerSeries.coeff_prod]
  apply v.abv_sum_le_of_card
  · rw [card_finsuppAntidiag_nat_eq_choose, card_univ]
    calc
      _ ≤ ((2^(d+n) : ℕ) : ℝ) := Nat.cast_le.mpr ((Nat.choose_le_two_pow ..).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
      _ ≤ _ := by
        rw [Nat.cast_pow, ← Nat.cast_add, ← mul_one (↑(d+n) : ℝ), exp_nat_mul]
        have : ((2:ℕ):ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using add_one_le_exp (1:ℝ)
        exact pow_le_pow_left₀ (by positivity) this _
  · intro f hf
    have he := (mem_finsuppAntidiag.mp hf).1
    have h := v.abv_gradedProd_le f hd (he.trans_le hm) hb
      fun k hk i => hx k hk i (f i)
    rwa [he] at h

lemma abv_coeff_aeval_le {x : ι → PowerSeries K}
    (hb : ∀ k < d, 0 ≤ b k)
    (hx : ∀ k < d, ∀ i j, j ≤ n / (k+1) →
      v.abv (PowerSeries.coeff j (x i)) ≤ exp (b k + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h)
    {m : ℕ} (hm : m ≤ n) :
    v.abv (PowerSeries.coeff m (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + ((∑ k ∈ range d, b k) + B * m)) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum, add_assoc h, arch_add, add_assoc]
  have hk (z : ℤ) (q : PowerSeries K) :
      PowerSeries.coeff m (algebraMap ℤ (PowerSeries K) z * q) =
        (z:K) * PowerSeries.coeff m q := by rw [eq_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
  simp only [hk]
  apply v.abv_sum_intCast_mul_le
  · rwa [← MvPolynomial.norm_eq_sum]
  · intro f hf
    let y (i : Σ j : f.support, Fin (f j)) := x i.fst
    have he : ∏ j ∈ f.support, x j ^ f j = ∏ i, y i := by
      simpa [Fintype.prod_sigma, y] using (prod_attach f.support (fun j => x j ^ f j)).symm
    rw [he]
    apply v.abv_coeff_prod_le _ hb (fun k hk i => hx k hk i.fst) hm
    simpa [Fintype.card_sigma] using ((sum_attach f.support f).trans_le
      ((MvPolynomial.le_totalDegree hf).trans hd))

/-- If a linear bound is available in this absolute value, no harmonic sum
is needed. The slope need not be positive. -/
lemma abv_coeff_aeval_le_linear {x : ι → PowerSeries K} {A : ℝ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → v.abv (PowerSeries.coeff j (x i)) ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    v.abv (PowerSeries.coeff n (MvPolynomial.aeval x p)) ≤
      exp (v.arch (h + d + n) + (d * A + B * n)) := by
  simpa using (v.abv_coeff_aeval_le (b := fun _ => A) (B := B) (fun _ _ => hA)
    (fun _ _ i j hj => hx i j (hj.trans (Nat.div_le_self ..))) hd hp le_rfl)

end Emb

open Emb
variable [Field K]

/-- The joint coefficients through degree n (inclusive). -/
def jetCoeffs (n : ℕ) (x : ι → PowerSeries K) : ι × Fin (n+1) → K :=
  fun t => PowerSeries.coeff t.2 (x t.1)

lemma norm_map_coeff_aeval_le (σ : K →+* ℂ) {x : ι → PowerSeries K} {A B : ℝ} {d n : ℕ}
    (hA : 0 ≤ A)
    (hx : ∀ i j, j ≤ n → ‖σ (PowerSeries.coeff j (x i))‖ ≤ exp (A + B * j))
    {p : MvPolynomial ι ℤ} {h : ℝ}
    (hd : p.totalDegree ≤ d) (hp : ‖p‖ ≤ exp h) :
    ‖σ (PowerSeries.coeff n (MvPolynomial.aeval x p))‖ ≤
      exp (h + d + n + (d * A + B * n)) :=
  abv_coeff_aeval_le_linear ⟨none, σ⟩ hA hx hd hp

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
variable {d n : ℕ} {h : ℝ}

/-- Applying integral polynomials of degree ≤ d with coefficient sum ≤ exp h. -/
theorem affineHeight_jetCoeffs_aeval [Finite ι] (n : ℕ) (x : ι → PowerSeries K)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + ∑ k ∈ range d, affineHeight (jetCoeffs (n / (k+1)) x) := by
  let b (k : ℕ) (v : Emb K) := v.logsAff (jetCoeffs (n / (k+1)) x)
  let a (v : Emb K) := v.arch (h + d + n)
  have hb (k : ℕ) (v : Emb K) : 0 ≤ b k v := v.logsAff_nonneg (Set.finite_range _)
  suffices affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      mean K (fun v => a v + ∑ k ∈ range d, b k v) by
    rwa [mean_add a, mean_sum _ b, mean_arch, sum_congr rfl
      (fun k _ => mean_logsAff (Set.finite_range _))] at this
  apply affineHeight_le'
  · exact (light_arch _).add (light_sum (fun k _ => light_logsAff (Set.finite_range _)))
  · intro v
    exact add_nonneg (v.arch_nonneg (by positivity)) (sum_nonneg fun k _ => hb k v)
  · rintro v ⟨i,m⟩
    rw [← add_zero (∑ k ∈ range d, b k v), ← zero_mul (m.val : ℝ)]
    refine v.abv_coeff_aeval_le (fun k _ => hb k v) ?_ (hd i) (hp i) (Nat.lt_succ_iff.mp m.2)
    intro k _ i j hj
    rw [zero_mul, add_zero]
    exact v.abv_le_exp_logsAff (Set.finite_range (jetCoeffs (n / (k+1)) x))
      (i, ⟨j, Nat.lt_succ_iff.mpr hj⟩)

/-- Input coefficient height growing linearly. -/
theorem affineHeight_jetCoeffs_aeval_linear [Finite ι] (n : ℕ)
    {x : ι → PowerSeries K} {A B : ℝ}
    (hB : 0 ≤ B) (hx : ∀ m ≤ n, affineHeight (jetCoeffs m x) ≤ A + B * m)
    {p : κ → MvPolynomial ι ℤ}
    (hd : ∀ i, (p i).totalDegree ≤ d) (hh : 0 ≤ h) (hp : ∀ i, ‖p i‖ ≤ exp h) :
    affineHeight (jetCoeffs n (fun i => MvPolynomial.aeval x (p i))) ≤
      h + d + n + (d * A + B * n * (1 + log d)) := by
  apply (affineHeight_jetCoeffs_aeval n x hd hh hp).trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ k ∈ range d, (A + B * n * ((k+1 : ℕ) : ℝ)⁻¹) := by
      refine sum_le_sum fun k _ => (hx _ (Nat.div_le_self ..)).trans (add_le_add le_rfl ?_)
      rw [mul_assoc, ← div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left Nat.cast_div_le hB
    _ = d * A + B * n * harmonic d := by
      simp [sum_add_distrib, ← mul_sum, harmonic]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) (by positivity))

end OAI.NumberTheory.Transcendence.Arith

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.FormalHeight
section

/-!
# Linear height growth for formal series & holonomies

`LinearJetHeight` means the joint affine height of coefficients through degree n
is O(n+1). The condition is preserved by arithmetic, and also by integration
(lcm estimate). We apply it to formal holonomy series, both directions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open PowerSeries Real Emb

variable {K : Type*} [Field K] [CharZero K]

/-- Linear joint height growth (we'll use this over algebraic extensions of ℚ). -/
def LinearJetHeight (f : K⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, affineHeight (fun i : Fin (n+1) => coeff i f) ≤ C * (n+1)

namespace LinearJetHeight

variable {f g : K⟦X⟧}

lemma map_iff {L : Type*} [Field L] [CharZero L] (φ : K →+* L) :
    LinearJetHeight (map φ f) ↔ LinearJetHeight f := by
  simp_rw [LinearJetHeight, coeff_map, affineHeight_map φ (fun i : Fin (_+1) => coeff i f)]

variable [Algebra.IsAlgebraic ℚ K]

lemma family {ι : Type*} [Finite ι] {F : ι → K⟦X⟧} (h : ∀ i, LinearJetHeight (F i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, affineHeight (jetCoeffs n F) ≤ C * (n + 1) := by
  let := Fintype.ofFinite ι
  choose c hc hc' using h
  refine ⟨∑ i, c i, Finset.sum_nonneg fun _ _ => hc _, fun n => ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun _ _ => hc' _ n)
  exact affineHeight_le_sum_of_cover (fun _ _ => Set.finite_range _)
    (fun i => ⟨i.1, Finset.mem_univ _, i.2, rfl⟩)

lemma add (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f + g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+a+b, by positivity, fun n => ?_⟩
  simp_rw [map_add]
  refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  linarith [hf n, hg n, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma mul (hf : LinearJetHeight f) (hg : LinearJetHeight g) : LinearJetHeight (f * g) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨1+(a+b), by positivity, fun n => ?_⟩
  have ba := (budget_logsAff (Set.finite_range _)).mono (hf n)
  have bb := (budget_logsAff (Set.finite_range _)).mono (hg n)
  rw [add_mul, add_mul, one_mul]
  refine ((budget_arch (by positivity)).add (ba.add bb)).aff ?_
  intro v i
  rw [coeff_mul]
  apply v.abv_sum_le_of_card
  · refine le_trans ?_ (add_one_le_exp _)
    rw [Finset.Nat.card_antidiagonal]
    exact_mod_cast (by omega : i.val + 1 ≤ n + 1 + 1)
  intro u hu
  replace hu : u.1 + u.2 = i.val := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  rw [map_mul, exp_add]
  refine mul_le_mul ?_ ?_ (v.abv.nonneg _) (exp_nonneg _)
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i f)) ⟨u.1,by omega⟩
  · exact v.abv_le_exp_logsAff (Set.finite_range (fun i : Fin (n+1) => coeff i g)) ⟨u.2,by omega⟩

lemma of_finite_range (h : (Set.range (fun i => coeff i f)).Finite) : LinearJetHeight f :=
  ⟨_, affineHeight_nonneg (fun i => coeff i f), fun n =>
    (affineHeight_comp_le h Fin.val).trans (le_mul_of_one_le_right
      (affineHeight_nonneg _) (by simp))⟩

lemma const (x : K) : LinearJetHeight (C x) := by
  refine of_finite_range (((Set.finite_singleton x).insert (0 : K)).subset ?_)
  rintro _ ⟨i,rfl⟩; by_cases h : i = 0 <;> simp [coeff_C,h]

end LinearJetHeight

variable [Algebra.IsAlgebraic ℚ K]

/-- Series of linear height growth. -/
def linearJetAlgebra (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] :
    Subalgebra K K⟦X⟧ := {
  carrier := {f | LinearJetHeight f}
  , add_mem' := LinearJetHeight.add
  mul_mem' := LinearJetHeight.mul
  algebraMap_mem' x := by rw [PowerSeries.algebraMap_apply]; exact LinearJetHeight.const _ }

lemma mem_linearJetAlgebra (f : K⟦X⟧) : f ∈ linearJetAlgebra K ↔ LinearJetHeight f := Iff.rfl

lemma affineHeight_reciprocals (n : ℕ) :
    affineHeight (fun i : Fin (n+1) => (i.val : K)⁻¹) ≤ 7 * n := by
  have hd : (denom n 1 : ℝ) ≤ Real.exp (7*n) := by
    rw [← log_le_iff_le_exp (Nat.cast_pos.mpr (denom.pos ..))]
    simpa only [Nat.cast_one, Real.log_one, add_zero, mul_one] using denom.log_bound n 1
  have hdσ (σ : K →+* ℂ) : ‖σ (denom n 1)‖ ≤ Real.exp (7*n) := by simpa using hd
  refine affineHeight_le_of_denom (Set.finite_range _) (by positivity)
    (Nat.cast_ne_zero.mpr (denom.ne_zero n 1)) (isIntegral_natCast _) hdσ ?_ ?_
  · rintro ⟨i,hi⟩
    change IsIntegral ℤ (_ * (i : K)⁻¹)
    rcases Nat.eq_zero_or_pos i with rfl | hl
    · simp; exact isIntegral_zero
    obtain ⟨k,hk⟩ := (denom.dvd_self hl).trans (denom.dvd_mono (show i ≤ n by omega) le_rfl)
    rw [hk, Nat.cast_mul, mul_comm _ (k:K), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hl.ne'), mul_one]
    exact isIntegral_natCast _
  intro σ i
  rw [map_mul, norm_mul, map_inv₀, map_natCast σ i.val, norm_inv, Complex.norm_natCast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hdσ σ)
  rcases Nat.eq_zero_or_pos i.val with h|h
  · simp [h]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast h)

lemma LinearJetHeight.integrate {f : K⟦X⟧} (hf : LinearJetHeight f) :
    LinearJetHeight (Curves.FormalHol.prim f) := by
  obtain ⟨c, hc, hh⟩ := hf
  refine ⟨c + 7, by positivity, fun n => ?_⟩
  have hc' (i : ℕ) :
      coeff i (Curves.FormalHol.prim f) = coeff i.pred f * (i : K)⁻¹ := by
    cases i with
    | zero => simp [Curves.FormalHol.constantCoeff_prim]
    | succ => simp [Curves.FormalHol.coeff_succ_prim, div_eq_mul_inv]
  simp_rw [hc']
  rw [add_mul]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ?_ ((affineHeight_reciprocals n).trans (by linarith)))
  exact (affineHeight_comp_le (Set.finite_range (fun i : Fin (n+1) => coeff i f))
    (fun i : Fin (n+1) => ⟨i.val.pred, (Nat.pred_le _).trans_lt i.isLt⟩)).trans (hh n)

end OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.Curves

open Arith PowerSeries

/-- Lift word series lying in a subring; apply for inverting a normalized frame. -/
lemma Series.inverse_mem {R S α : Type*} [CommRing R] [SetLike S R] [SubringClass S R]
    {b : Bound} (B : S) {f : Series R α b} (h : ∀ l, f l ∈ B) (ha : Series.aug f = 1) (l) :
    Ring.inverse f l ∈ B := by
  let φ : B →+* R := SubringClass.subtype B
  let g : Series B α b := Series.of fun l => ⟨_, h l⟩
  have hg : Series.map φ g = f := by apply Series.ext; intro l hl; simp only [Series.map_apply, g, Series.of_apply _ hl]; rfl
  have hu : Series.aug g = 1 := by
    rw [← hg, Series.aug_map] at ha
    ext
    exact ha
  rw [← hg, ← Series.map_ring_inverse _ (Series.isUnit_of_aug_one hu), Series.map_apply]
  exact (Ring.inverse g l).property

namespace FormalHol

variable {K α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  {ω : α → K⟦X⟧}

lemma frame_height (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (frame n ω l) := by
  by_cases hl : l.length ≤ n
  · rw [frame_apply n _ hl]
    clear hl
    induction l with
    | nil => rw [word]; exact (linearJetAlgebra K).one_mem
    | cons a l ih =>
      rw [word]
      exact ((h a).mul ih).integrate
  rw [Series.apply_long (frame n ω) hl]
  exact (linearJetAlgebra K).zero_mem

lemma frame_height_inv (h : ∀ a, LinearJetHeight (ω a)) (n l) :
    LinearJetHeight (Ring.inverse (frame n ω) l) :=
  Series.inverse_mem (linearJetAlgebra K) (frame_height h n) (aug_frame ..) l

end FormalHol

end OAI.NumberTheory.Transcendence.Curves

end
end
end
