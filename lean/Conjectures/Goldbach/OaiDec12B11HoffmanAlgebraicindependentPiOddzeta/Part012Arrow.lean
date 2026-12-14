import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.FiniteStability
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Analytic.Plots
section

/-!
# Plot spaces

A small framework for complex and smooth manifolds used throughout the analytic geometry part
of the project. Following the idea of diffeology, equip a topological space with distinguished
germs of maps from model spaces (“plots”). We use **two** types of plot: smooth and holomorphic,
with the latter finer. A smooth map preserves smooth plots; a holomorphic map preserves **both**
kinds of plot. Always require continuity, and that regularity holds on a neighbourhood --
`SmoothAt` means smooth **near** a point, i.e. a single neighbourhood for all derivative orders;
`SmoothOn` similarly means smooth near a set.

This permits products, arbitrary subspaces, quotients and spaces of varying dimension in
addition to pure manifolds, with pullbacks along maps defined even just near a point. We'll
build differential forms in this generality. On manifolds we can just use charts, and on open
sets in model spaces we recover ordinary analysis (Mathlib's `ContDiff` and `AnalyticAt`).
The terminology “holomorphic” for more general plot structures does not imply that the
structure comes from analytic geometry, e.g. we make no claim of agreement of function
sheaves on singular complex spaces!

Main notions:

* `Plots X` typeclass defining `PlotAt` (`Cn` denotes coordinate space);
* `RegAt k f x`, `RegOn k f s`, also denoted `SmoothAt` etc. if regularity `k` is `.smooth`,
  and `HolAt` etc. if `.hol`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Coordinate space. -/
abbrev Cn (n : ℕ) := Fin n → ℂ

/-- Regularity. `.smooth ≤ .hol`. -/
inductive Reg where
| smooth
| hol
deriving DecidableEq

namespace Reg

instance : PartialOrder Reg where
  le i j := i = smooth ∨ j = hol
  le_refl i := by cases i <;> simp
  le_trans i j k := by cases i <;> cases j <;> cases k <;> simp
  le_antisymm i j := by cases i <;> cases j <;> simp

@[simp] lemma smooth_le (k : Reg) : smooth ≤ k := .inl rfl
@[simp] lemma le_hol (k : Reg) : k ≤ hol := .inr rfl
@[simp] lemma not_hol_le_smooth : ¬ hol ≤ smooth := by rintro (h|h) <;> cases h
@[simp] lemma le_smooth {k : Reg} : k ≤ smooth ↔ k = smooth :=
  ⟨(·.antisymm (smooth_le k)), le_of_eq⟩
@[simp] lemma hol_le {k : Reg} : hol ≤ k ↔ k = hol :=
  ⟨(le_hol k).antisymm, fun h => le_of_eq h.symm⟩

end Reg

variable {k l : Reg}

/-- Smooth on a neighbourhood (vector-space version). -/
def SmoothNear {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace SmoothNear
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  {f f' : E → F} {g : F → G} {x : E}

protected lemma contDiffAt (h : SmoothNear f x) : ContDiffAt ℝ ∞ f x :=
  mem_of_mem_nhds h

protected lemma eventually (h : SmoothNear f x) : ∀ᶠ y in 𝓝 x, SmoothNear f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : SmoothNear f x) : ContinuousAt f x :=
  h.contDiffAt.continuousAt

protected lemma congr (h : SmoothNear f x) (he : f =ᶠ[𝓝 x] f') : SmoothNear f' x :=
  (Eventually.and h (eventually_eventually_nhds.mpr he.symm)).mono fun _ hy =>
    hy.1.congr_of_eventuallyEq hy.2

protected lemma comp (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x :=
  (Eventually.and hf (hf.continuousAt.tendsto.eventually hg)).mono fun _ hy => hy.2.comp _ hy.1

lemma of_contDiff (h : ContDiff ℝ ∞ f) : SmoothNear f x :=
  .of_forall (fun _ => h.contDiffAt)

lemma of_analyticAt [NormedSpace ℂ E] [NormedSpace ℂ F] [CompleteSpace F]
    (h : AnalyticAt ℂ f x) : SmoothNear f x :=
  h.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ

end SmoothNear

section
variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
  [NormedSpace ℂ E] [NormedSpace ℂ F] [NormedSpace ℂ G]
  {f f' : E → F} {g : F → G} {x : E}

/-- Regularity in model spaces. -/
def ModelRegAt (k : Reg) (f : E → F) (x : E) : Prop := match k with
  | .smooth => SmoothNear f x
  | .hol => AnalyticAt ℂ f x

namespace ModelRegAt

protected lemma congr (h : ModelRegAt k f x) (he : f =ᶠ[𝓝 x] f') : ModelRegAt k f' x := by
  cases k
  · exact SmoothNear.congr h he
  · exact AnalyticAt.congr h he

protected lemma comp (hg : ModelRegAt k g (f x)) (hf : ModelRegAt k f x) :
    ModelRegAt k (g ∘ f) x := by
  cases k
  · exact SmoothNear.comp hg hf
  · exact AnalyticAt.comp hg hf

protected lemma const {y : F} : ModelRegAt k (fun _ => y) x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_const
  · exact analyticAt_const

protected lemma id : ModelRegAt k id x := by
  cases k
  · exact SmoothNear.of_contDiff contDiff_id
  · exact analyticAt_id

variable [CompleteSpace F]

protected lemma smoothNear (h : ModelRegAt k f x) : SmoothNear f x := by
  cases k
  · exact h
  · exact .of_analyticAt h

protected lemma mono (h : ModelRegAt k f x) (le : l ≤ k) : ModelRegAt l f x := by
  cases l
  · exact h.smoothNear
  · cases Reg.hol_le.mp le; exact h

protected lemma continuousAt (h : ModelRegAt k f x) : ContinuousAt f x :=
  h.smoothNear.continuousAt

protected lemma eventually (h : ModelRegAt k f x) : ∀ᶠ y in 𝓝 x, ModelRegAt k f y := by
  cases k
  · exact SmoothNear.eventually h
  · exact AnalyticAt.eventually_analyticAt h

end ModelRegAt
end

/-- A space with specified smooth and holomorphic plots. See the module docstring. -/
class Plots (X : Type*) [TopologicalSpace X] where
  /-- A plot of regularity `k` near a point in `Cn n`. -/
  PlotAt (k : Reg) {n : ℕ} : (Cn n → X) → Cn n → Prop
  congr {k : Reg} {n : ℕ} {f g : Cn n → X} {x : Cn n} :
    PlotAt k f x → f =ᶠ[𝓝 x] g → PlotAt k g x
  eventually {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ∀ᶠ y in 𝓝 x, PlotAt k f y
  continuousAt {k : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → ContinuousAt f x
  const {k : Reg} {n : ℕ} {x : Cn n} {c : X} : PlotAt k (fun _ => c) x
  mono {k l : Reg} {n : ℕ} {f : Cn n → X} {x : Cn n} :
    PlotAt k f x → l ≤ k → PlotAt l f x
  precomp {k : Reg} {m n : ℕ} {f : Cn n → X} {g : Cn m → Cn n} {x : Cn m} :
    PlotAt k f (g x) → ModelRegAt k g x → PlotAt k (f ∘ g) x

export Plots (PlotAt)

namespace Plots.PlotAt

alias congr := Plots.congr
alias eventually := Plots.eventually
alias continuousAt := Plots.continuousAt
alias const := Plots.const
alias mono := Plots.mono
alias precomp := Plots.precomp

end Plots.PlotAt

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]

/-- A map between plot spaces, smooth or holomorphic near a point. -/

def RegAt (k : Reg) (f : X → Y) (x : X) : Prop :=
  ∀ᶠ y in 𝓝 x, ContinuousAt f y ∧
    ∀ ⦃l : Reg⦄, l ≤ k → ∀ ⦃n : ℕ⦄ ⦃p : Cn n → X⦄ ⦃t : Cn n⦄,
      p t = y → PlotAt l p t → PlotAt l (f ∘ p) t

/-- See `RegAt`. -/
abbrev SmoothAt (f : X → Y) (x : X) := RegAt Reg.smooth f x
/-- See `RegAt`. -/
abbrev HolAt (f : X → Y) (x : X) := RegAt Reg.hol f x

/-- Regular near a set. This is a condition on the germs at every point of the set,
not on the restriction. -/
def RegOn (k : Reg) (f : X → Y) (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → RegAt k f x

/-- See `RegOn`. -/
abbrev SmoothOn (f : X → Y) (s : Set X) := RegOn Reg.smooth f s
/-- See `RegOn`. -/
abbrev HolOn (f : X → Y) (s : Set X) := RegOn Reg.hol f s

variable {f f' : X → Y} {x : X} {g : Y → Z}

namespace RegAt

protected lemma eventually (h : RegAt k f x) : ∀ᶠ y in 𝓝 x, RegAt k f y :=
  eventually_eventually_nhds.mpr h

protected lemma continuousAt (h : RegAt k f x) : ContinuousAt f x :=
  (Filter.Eventually.self_of_nhds h).1

lemma comp_plot_of_le {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (le : l ≤ k) (hp : PlotAt l p t) : PlotAt l (f ∘ p) t :=
  (Filter.Eventually.self_of_nhds h).2 le rfl hp

lemma comp_plot {n : ℕ} {p : Cn n → X} {t : Cn n} (h : RegAt k f (p t))
    (hp : PlotAt k p t) : PlotAt k (f ∘ p) t :=
  h.comp_plot_of_le le_rfl hp

protected lemma mono (h : RegAt k f x) (le : l ≤ k) : RegAt l f x :=
  Eventually.mono h fun _ hy => ⟨hy.1, fun _ hl' => hy.2 (hl'.trans le)⟩

lemma smoothAt (h : RegAt k f x) : SmoothAt f x := h.mono (Reg.smooth_le k)

lemma of_holAt (h : HolAt f x) : RegAt k f x := h.mono (Reg.le_hol k)

protected lemma congr (h : RegAt k f x) (he : f =ᶠ[𝓝 x] f') : RegAt k f' x := by
  filter_upwards [h, eventually_eventually_nhds.mpr he] with y hy he'
  refine ⟨hy.1.congr he', ?_⟩
  rintro _ le _ _ _ rfl hp
  exact (hy.2 le rfl hp).congr (hp.continuousAt.tendsto.eventually he')

protected lemma comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (g ∘ f) x := by
  filter_upwards [hf.eventually, hf.continuousAt.tendsto.eventually hg.eventually] with y hf' hg'
  refine ⟨hg'.continuousAt.comp hf'.continuousAt, ?_⟩
  rintro _ le _ p t rfl hp
  exact hg'.comp_plot_of_le (p := f ∘ p) le (hf'.comp_plot_of_le le hp)

lemma fun_comp (hg : RegAt k g (f x)) (hf : RegAt k f x) : RegAt k (fun y => g (f y)) x :=
  hg.comp hf

lemma regOn (h : RegAt k f x) : ∃ s ∈ 𝓝 x, RegOn k f s :=
  ⟨{y | RegAt k f y}, h.eventually, fun _ hy => hy⟩

end RegAt

lemma isOpen_regAt : IsOpen {x | RegAt k f x} :=
  isOpen_iff_mem_nhds.2 fun _ h => RegAt.eventually h

lemma regAt_const {c : Y} : RegAt k (fun _ => c) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ _ _ _ _ _ => Plots.const⟩

lemma regAt_id : RegAt k (fun x => x) x :=
  Eventually.of_forall fun _ => ⟨continuousAt_id, fun _ _ _ _ _ _ hp => hp⟩

variable {s t : Set X} {u : Set Y}

namespace RegOn

protected lemma regAt (h : RegOn k f s) (hx : x ∈ s) : RegAt k f x := h hx

protected lemma continuousOn (h : RegOn k f s) : ContinuousOn f s :=
  fun _ hx => (h hx).continuousAt.continuousWithinAt

protected lemma mono (h : RegOn k f s) (ht : t ⊆ s) : RegOn k f t := fun _ hx => h (ht hx)

protected lemma of_le (h : RegOn k f s) (le : l ≤ k) : RegOn l f s :=
  fun _ hx => (h hx).mono le

protected lemma smoothOn (h : RegOn k f s) : SmoothOn f s := h.of_le (Reg.smooth_le k)

lemma congr' (h : RegOn k f s) (he : ∀ x ∈ s, f =ᶠ[𝓝 x] f') : RegOn k f' s :=
  fun _ hx => (h hx).congr (he _ hx)

protected lemma congr (h : RegOn k f s) (hs : IsOpen s) (he : EqOn f f' s) : RegOn k f' s :=
  h.congr' fun _ hx => (hs.eventually_mem hx).mono fun _ hy => he hy

protected lemma comp (hg : RegOn k g u) (hf : RegOn k f s) (hm : MapsTo f s u) :
    RegOn k (g ∘ f) s :=
  fun _ hx => (hg (hm hx)).comp (hf hx)

end RegOn

lemma regOn_const {c : Y} : RegOn k (fun _ => c) s := fun _ _ => regAt_const

lemma regOn_id : RegOn k id s := fun _ _ => regAt_id

/-! ## Initial structures -/

section Initial
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (pr : ∀ i, A → T i) (d : I → Set A)

/-- Initial structure for a family of maps on local domains.
Usually `pr i` is continuous on an open `d i`. -/
abbrev Plots.initial : Plots A where
  PlotAt k _ p t :=
    ∀ᶠ b in 𝓝 t, ContinuousAt p b ∧ ∀ i, p b ∈ d i → PlotAt k (pr i ∘ p) b
  congr h he := by
    filter_upwards [h, he, eventually_eventually_nhds.mpr he] with b hb he' he''
    refine ⟨hb.1.congr he'', fun i hi => ?_⟩
    rw [← he'] at hi
    exact (hb.2 i hi).congr (EventuallyEq.fun_comp he'' (pr i))
  eventually := eventually_eventually_nhds.mpr
  continuousAt h := (Eventually.self_of_nhds h).1
  const := Eventually.of_forall fun _ => ⟨continuousAt_const, fun _ _ => Plots.const⟩
  mono h le := h.mono fun _ hb => ⟨hb.1, fun i hi => (hb.2 i hi).mono le⟩
  precomp hp hg := by
    filter_upwards [hg.continuousAt.tendsto.eventually hp, hg.eventually] with b hb hg'
    exact ⟨hb.1.comp hg'.continuousAt, fun i hi => (hb.2 i hi).precomp hg'⟩

lemma regOn_initial (i : I) (hd : IsOpen (d i)) (hc : ContinuousOn (pr i) (d i)) :
    letI := Plots.initial pr d
    RegOn k (pr i) (d i) := by
  intro a ha
  filter_upwards [hd.eventually_mem ha] with b hb
  refine ⟨hc.continuousAt (hd.mem_nhds hb), ?_⟩
  rintro l _ _ _ _ rfl hp
  exact (Eventually.self_of_nhds hp).2 i hb

lemma regAt_initial {h : X → A}
    (hreg : ∀ᶠ y in 𝓝 x, ContinuousAt h y ∧
      ∀ i, h y ∈ d i → RegAt k (pr i ∘ h) y) :
    letI := Plots.initial pr d
    RegAt k h x := by
  filter_upwards [hreg, eventually_eventually_nhds.mpr hreg] with y hy hy'
  refine ⟨hy.1, ?_⟩
  rintro l le _ p t rfl hp
  filter_upwards [hp.continuousAt.tendsto.eventually hy', hp.eventually] with b hb hp'
  exact ⟨hb.1.comp hp'.continuousAt, fun i hi => (hb.2 i hi).comp_plot_of_le le hp'⟩

end Initial
section Induced
variable {A : Type*} [TopologicalSpace A] (j : A → Y)

/-- Initial structure for a single map. -/
abbrev Plots.induced : Plots A :=
  Plots.initial (fun _ : Unit => j) (fun _ => univ)

lemma regAt_induced (hj : Continuous j) {a : A} :
    letI := Plots.induced j
    RegAt k j a :=
  regOn_initial (k := k) (fun _ => j) (fun _ => univ) () isOpen_univ hj.continuousOn (mem_univ a)

lemma regAt_induced_of_comp {h : X → A} (hc : ∀ᶠ y in 𝓝 x, ContinuousAt h y)
    (hreg : RegAt k (j ∘ h) x) :
    letI := Plots.induced j
    RegAt k h x :=
  regAt_initial (fun _ : Unit => j) (fun _ => univ)
    ((hc.and hreg.eventually).mono fun _ hy => ⟨hy.1, fun _ _ => hy.2⟩)

lemma regAt_induced_iff (hj : IsInducing j) {h : X → A} :
    letI := Plots.induced j
    RegAt k h x ↔ RegAt k (j ∘ h) x := by
  let := Plots.induced j
  refine ⟨fun hh => (regAt_induced j hj.continuous).comp hh, fun hh =>
    regAt_induced_of_comp j ?_ hh⟩
  exact hh.eventually.mono fun _ hy => hj.continuousAt_iff.mpr hy.continuousAt

end Induced

section Subtype

instance {p : X → Prop} : Plots (Subtype p) :=
  Plots.induced Subtype.val

lemma regAt_subtype {p : Y → Prop} {h : X → Subtype p} :
    RegAt k h x ↔ RegAt k (fun x => (h x : Y)) x :=
  regAt_induced_iff Subtype.val (IsInducing.subtypeVal (t := {y | p y}))

lemma regAt_subtype_val {p : X → Prop} {x : Subtype p} :
    RegAt k (fun y => y.1) x :=
  regAt_induced Subtype.val continuous_subtype_val

lemma RegAt.subtype_val {p : Y → Prop} {h : X → Subtype p} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : Y)) x := regAt_subtype.mp hh

lemma RegAt.subtype_mk {p : Y → Prop} (hf : RegAt k f x) (hp : ∀ x, p (f x)) :
    RegAt k (fun x => (⟨f x, hp x⟩ : Subtype p)) x :=
  regAt_subtype.mpr hf

lemma RegAt.restrict (hf : RegAt k f x) (hx : x ∈ s) :
    RegAt k (s.domRestrict f) ⟨x, hx⟩ :=
  hf.comp (f := Subtype.val) regAt_subtype_val

end Subtype

/-! ## Products -/

instance : Plots (X × Y) where
  PlotAt k _ p t := PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t
  congr h he := ⟨h.1.congr (he.fun_comp _), h.2.congr (he.fun_comp _)⟩
  eventually h := h.1.eventually.and h.2.eventually
  continuousAt h := h.1.continuousAt.prodMk_nhds h.2.continuousAt
  mono h le := ⟨h.1.mono le, h.2.mono le⟩
  precomp hp hg := ⟨hp.1.precomp hg, hp.2.precomp hg⟩
  const := ⟨Plots.const, Plots.const⟩

lemma plotAt_prod {n : ℕ} {p : Cn n → X × Y} {t : Cn n} :
    PlotAt k p t ↔ PlotAt k (Prod.fst ∘ p) t ∧ PlotAt k (Prod.snd ∘ p) t := Iff.rfl

lemma regAt_fst {xy : X × Y} : RegAt k Prod.fst xy :=
  Eventually.of_forall fun _ => ⟨continuous_fst.continuousAt, fun _ _ _ _ _ _ hp => hp.1⟩

lemma regAt_snd {xy : X × Y} : RegAt k Prod.snd xy :=
  Eventually.of_forall fun _ => ⟨continuous_snd.continuousAt, fun _ _ _ _ _ _ hp => hp.2⟩

lemma RegAt.fst {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).1) x :=
  regAt_fst.comp hh

lemma RegAt.snd {h : X → Y × Z} (hh : RegAt k h x) : RegAt k (fun x => (h x).2) x :=
  regAt_snd.comp hh

lemma RegAt.prodMk {h : X → Z} (hf : RegAt k f x) (hh : RegAt k h x) :
    RegAt k (fun x => (f x, h x)) x := by
  filter_upwards [hf, hh] with y hf' hh'
  exact ⟨hf'.1.prodMk_nhds hh'.1, fun _ le _ _ _ he hp =>
    ⟨hf'.2 le he hp, hh'.2 le he hp⟩⟩

lemma regAt_prod {h : X → Y × Z} :
    RegAt k h x ↔ RegAt k (fun x => (h x).1) x ∧ RegAt k (fun x => (h x).2) x :=
  ⟨fun hh => ⟨hh.fst, hh.snd⟩, fun hh => hh.1.prodMk hh.2⟩

section Pi
variable {I : Type*} {T : I → Type*} [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  {h : X → ∀ i, T i}

instance : Plots (∀ i, T i) :=
  Plots.initial (fun i h => h i) (fun _ => univ)

lemma regAt_apply (i : I) {a : ∀ i, T i} : RegAt k (fun u => u i) a :=
  regOn_initial (k := k) (fun i (h : ∀ i, T i) => h i) (fun _ => univ) i isOpen_univ
    (continuous_apply i).continuousOn (mem_univ a)

lemma RegAt.apply (hh : RegAt k h x) (i : I) : RegAt k (fun x => h x i) x :=
  (regAt_apply i).comp hh

lemma regAt_pi' :
    RegAt k h x ↔ ∀ᶠ y in 𝓝 x, ∀ i, RegAt k (fun x => h x i) y :=
  ⟨fun hh => hh.eventually.mono fun _ hy => hy.apply,
    fun hh => regAt_initial (fun i (h : ∀ i, T i) => h i) (fun _ => univ)
      (hh.mono fun _ hy => ⟨continuousAt_pi.mpr fun i => (hy i).continuousAt, fun i _ => hy i⟩)⟩

lemma regAt_pi [Finite I] :
    RegAt k h x ↔ ∀ i, RegAt k (fun x => h x i) x :=
  ⟨fun hh => hh.apply,
    fun hh => regAt_pi'.mpr (eventually_all.mpr fun i => (hh i).eventually)⟩

lemma RegAt.pi [Finite I] (hh : ∀ i, RegAt k (fun x => h x i) x) :
    RegAt k (fun x i => h x i) x :=
  regAt_pi.mpr hh

lemma plotAt_pi [Finite I] {n : ℕ} {p : Cn n → ∀ i, T i} {t : Cn n} :
    PlotAt k p t ↔ ∀ i, PlotAt k (fun t => p t i) t := by
  refine ⟨fun hp i => (regAt_apply i).comp_plot hp, fun hp => ?_⟩
  have he : ∀ᶠ b in 𝓝 t, ∀ i, PlotAt k (fun t => p t i) b :=
    eventually_all.mpr fun i => (hp i).eventually
  exact he.mono fun _ hb => ⟨continuousAt_pi.mpr (fun i => (hb i).continuousAt), fun i _ => hb i⟩

end Pi

/-! ## Standard structures on vector spaces -/

/-- The smooth plots are standard. -/
class IsSmoothModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E] : Prop where
  plotAt_smooth {n : ℕ} {f : Cn n → E} {x : Cn n} :
    PlotAt .smooth f x ↔ SmoothNear f x

/-- Both kinds of plots are standard. -/
class IsHolModel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] : Prop extends IsSmoothModel E where
  plotAt_hol {n : ℕ} {f : Cn n → E} {x : Cn n} : PlotAt .hol f x ↔ AnalyticAt ℂ f x

export IsSmoothModel (plotAt_smooth)
export IsHolModel (plotAt_hol)

section
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Structure on a real vector space where **all smooth plots** count as holomorphic.
This is not used as the structure on ℝ or ℂ. -/
abbrev Plots.ofReal : Plots E where
  PlotAt _ := SmoothNear
  congr := SmoothNear.congr
  eventually := SmoothNear.eventually
  continuousAt := SmoothNear.continuousAt
  const := .of_contDiff contDiff_const
  mono h _ := h
  precomp h hg := h.comp hg.smoothNear

instance : @IsSmoothModel E _ _ (Plots.ofReal E) := by
  let := Plots.ofReal E
  exact { plotAt_smooth := .rfl }

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- Standard plots for a complex Banach space. -/
abbrev Plots.ofComplex : Plots E where
  PlotAt k := ModelRegAt k
  congr := ModelRegAt.congr
  eventually := ModelRegAt.eventually
  continuousAt := ModelRegAt.continuousAt
  const := .const
  mono := ModelRegAt.mono
  precomp := ModelRegAt.comp

instance isHolModel_ofComplex : @IsHolModel E _ _ _ (Plots.ofComplex E) := by
  let := Plots.ofComplex E
  exact { plotAt_smooth := .rfl, plotAt_hol := .rfl }

end

instance : Plots ℂ := Plots.ofComplex ℂ

instance : IsHolModel ℂ := isHolModel_ofComplex ℂ

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]

lemma plotAt_model [NormedSpace ℂ E] [IsHolModel E] {n : ℕ} {p : Cn n → E} {t : Cn n} :
    PlotAt k p t ↔ ModelRegAt k p t := by
  cases k
  · exact plotAt_smooth
  · exact plotAt_hol

instance [IsSmoothModel E] [IsSmoothModel F] : IsSmoothModel (E × F) where
  plotAt_smooth := by
    intros
    rw [plotAt_prod, plotAt_smooth, plotAt_smooth]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (Eventually.and h₁ h₂).mono fun _ hb => hb.1.prodMk hb.2
    · intro h
      exact ⟨Eventually.mono h fun _ hb => hb.fst, Eventually.mono h fun _ hb => hb.snd⟩

instance [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F] :
    IsHolModel (E × F) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intros
    rw [plotAt_prod, plotAt_hol, plotAt_hol]
    exact ⟨fun h => h.1.prod h.2, fun h =>
      ⟨analyticAt_fst.comp h, analyticAt_snd.comp h⟩⟩

section
variable {I : Type*} [Fintype I] {T : I → Type*}
  [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)] [∀ i, Plots (T i)]

instance [∀ i, IsSmoothModel (T i)] : IsSmoothModel (∀ i, T i) where
  plotAt_smooth := by
    intros
    rw [plotAt_pi]
    simp only [plotAt_smooth, SmoothNear, contDiffAt_pi, eventually_all]

instance [∀ i, NormedSpace ℂ (T i)] [∀ i, IsHolModel (T i)] :
    IsHolModel (∀ i, T i) where
  toIsSmoothModel := inferInstance
  plotAt_hol := by
    intro n p t
    rw [plotAt_pi]
    simp only [plotAt_hol]
    exact (analyticAt_pi_iff (f := fun i t => p t i)).symm

end

/-! Thus `Cn` has the standard plots. A map from it to **any** space is regular
if and only if it is a plot. -/

lemma regAt_cn {n : ℕ} {p : Cn n → X} {t : Cn n} :
    RegAt k p t ↔ PlotAt k p t := by
  constructor
  · intro h
    have hid : PlotAt k id t := plotAt_model.mpr .id
    exact h.comp_plot (p := id) hid
  · intro hp
    filter_upwards [hp.eventually] with b hb
    refine ⟨hb.continuousAt, ?_⟩
    rintro l le _ _ _ rfl hq
    exact (hb.mono le).precomp (plotAt_model.mp hq)

alias ⟨RegAt.plotAt, Plots.PlotAt.regAt⟩ := regAt_cn

instance : Plots ℝ := Plots.induced Complex.ofReal

lemma regAt_ofReal_iff {h : X → ℝ} :
    RegAt k (fun x => (h x : ℂ)) x ↔ RegAt k h x :=
  (regAt_induced_iff _ Complex.isometry_ofReal.isEmbedding.isInducing).symm

lemma RegAt.ofReal {h : X → ℝ} (hh : RegAt k h x) :
    RegAt k (fun x => (h x : ℂ)) x := regAt_ofReal_iff.mpr hh

instance : IsSmoothModel ℝ where
  plotAt_smooth := by
    intro n p t
    rw [← regAt_cn, ← regAt_ofReal_iff, regAt_cn, plotAt_smooth]
    exact ⟨fun h => (SmoothNear.of_contDiff Complex.reCLM.contDiff).comp h,
      fun h => (SmoothNear.of_contDiff Complex.ofRealCLM.contDiff).comp h⟩

lemma SmoothNear.smoothAt [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : SmoothNear f x) : SmoothAt f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  cases Reg.le_smooth.mp le
  exact plotAt_smooth.mpr (hy.comp (plotAt_smooth.mp hp))

lemma smoothAt_of_contDiff [IsSmoothModel E] [IsSmoothModel F]
    {f : E → F} {x : E} (h : ContDiff ℝ ∞ f) : SmoothAt f x :=
  (SmoothNear.of_contDiff h).smoothAt

section
variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [CompleteSpace F] {f : E → F} {x : E}

lemma ModelRegAt.regAt (h : ModelRegAt k f x) : RegAt k f x := by
  filter_upwards [h.eventually] with y hy
  refine ⟨hy.continuousAt, ?_⟩
  rintro l le _ _ _ rfl hp
  exact plotAt_model.mpr ((hy.mono le).comp (plotAt_model.mp hp))

lemma holAt_of_analyticAt (h : AnalyticAt ℂ f x) : HolAt f x :=
  ModelRegAt.regAt h

end

end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Analytic.Models
section

/-!
# Model spaces

Between standard finite-dimensional spaces, plot-regularity is equivalent to the standard
notion of smoothness (throughout: **on a neighbourhood**) or holomorphy. Also, regularity of
algebraic operations.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

variable {k : Reg}

/-- A splitting of a real vector space through complex coordinate space. -/
structure CnSplit (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  inc : E →L[ℝ] Cn n
  proj : Cn n →L[ℝ] E
  proj_inc (x : E) : proj (inc x) = x

@[simp] alias projb57p0 := CnSplit.proj_inc

/-- Finite dimensional spaces are retracts. -/
def CnSplit.ofFiniteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CnSplit E :=
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let i : (Fin n → ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.pi fun j => Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  let p : Cn n →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j)
  ⟨n, i.comp e.toContinuousLinearMap, e.symm.toContinuousLinearMap.comp p, e.symm_apply_apply⟩

section Model

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [Plots E] [Plots F]
  {f : E → F} {x : E}

section Smooth
variable [IsSmoothModel E] [IsSmoothModel F]

lemma smoothAt_clm (L : E →L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

lemma smoothAt_cle (L : E ≃L[ℝ] F) : SmoothAt (fun x => L x) x :=
  smoothAt_of_contDiff L.contDiff

variable [FiniteDimensional ℝ E]

lemma RegAt.smoothNear (hf : RegAt k f x) : SmoothNear f x := by
  let S := CnSplit.ofFiniteDimensional E
  have h : SmoothNear (f ∘ S.proj) (S.inc x) :=
    plotAt_smooth.mp (((S.proj_inc x).symm ▸ hf.smoothAt : SmoothAt f (S.proj (S.inc x))).comp
      (smoothAt_clm S.proj)).plotAt
  refine (h.comp (.of_contDiff S.inc.contDiff)).congr (Eventually.of_forall fun y => ?_)
  exact congrArg f (S.proj_inc y)

lemma RegAt.contDiffAt (hf : RegAt k f x) : ContDiffAt ℝ ∞ f x :=
  hf.smoothNear.contDiffAt

lemma RegAt.differentiableAt (hf : RegAt k f x) : DifferentiableAt ℝ f x :=
  hf.contDiffAt.differentiableAt (by simp)

lemma smoothAt_iff : SmoothAt f x ↔ ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y :=
  ⟨RegAt.smoothNear, SmoothNear.smoothAt⟩

lemma RegOn.contDiffOn {s : Set E} (hf : RegOn k f s) : ContDiffOn ℝ ∞ f s :=
  fun _ hx => (hf hx).contDiffAt.contDiffWithinAt

lemma smoothOn_iff {s : Set E} (hs : IsOpen s) :
    SmoothOn f s ↔ ContDiffOn ℝ ∞ f s :=
  ⟨RegOn.contDiffOn, fun hf _ hx => smoothAt_iff.mpr <|
    (hs.eventually_mem hx).mono fun _ hy => hf.contDiffAt (hs.mem_nhds hy)⟩

lemma forall_smoothAt : (∀ x, SmoothAt f x) ↔ ContDiff ℝ ∞ f := by
  rw [← contDiffOn_univ, ← smoothOn_iff isOpen_univ]
  exact ⟨fun h _ _ => h _, fun h _ => h (mem_univ _)⟩

end Smooth

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]

lemma holAt_of_smooth_analytic (hs : SmoothAt f x)
    (ha : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ f y) : HolAt f x := by
  filter_upwards [hs.eventually, ha] with y hs' ha'
  refine ⟨hs'.continuousAt, ?_⟩
  rintro (_|_) _ _ _ _ rfl hp
  · exact hs'.comp_plot hp
  · exact plotAt_hol.mpr (ha'.comp (plotAt_hol.mp hp))

lemma regAt_of_entire (hs : ContDiff ℂ ∞ f) (ha : ∀ x, AnalyticAt ℂ f x) :
    RegAt k f x :=
  (holAt_of_smooth_analytic (smoothAt_of_contDiff (hs.restrict_scalars ℝ))
    (Eventually.of_forall ha)).of_holAt

lemma regAt_clm (L : E →L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

lemma regAt_cle (L : E ≃L[ℂ] F) : RegAt k (fun x => L x) x :=
  regAt_of_entire L.contDiff L.analyticAt

variable [FiniteDimensional ℂ E]

lemma RegAt.analyticAt (hf : HolAt f x) : AnalyticAt ℂ f x := by
  let e : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hf' : HolAt f (e.symm (e x)) := by simpa using hf
  have h : AnalyticAt ℂ (f ∘ e.symm) (e x) :=
    plotAt_hol.mp (hf'.comp (regAt_cle _)).plotAt
  exact (h.comp (e.analyticAt x)).congr
    (Eventually.of_forall fun y => congrArg f (e.symm_apply_apply y))

lemma RegOn.analyticOnNhd {s : Set E} (hf : HolOn f s) : AnalyticOnNhd ℂ f s :=
  fun _ hx => (hf hx).analyticAt

variable [CompleteSpace F]

lemma holAt_iff : HolAt f x ↔ AnalyticAt ℂ f x :=
  ⟨RegAt.analyticAt, holAt_of_analyticAt⟩

lemma holOn_iff {s : Set E} : HolOn f s ↔ AnalyticOnNhd ℂ f s :=
  ⟨RegOn.analyticOnNhd, fun hf _ hx => holAt_iff.mpr (hf _ hx)⟩

end Model

/-! ## Algebra operations

These classes allow using e.g. `RegAt.add` uniformly for real smooth addition, complex analytic
addition, or even group laws on manifolds.
-/

class RegAdd (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Add Y] : Prop where
  regAt_add {y : Y × Y} : RegAt k (fun z => z.1 + z.2) y

class RegNeg (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Neg Y] : Prop where
  regAt_neg {y : Y} : RegAt k Neg.neg y

class RegMul (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Mul Y] : Prop where
  regAt_mul {y : Y × Y} : RegAt k (fun z => z.1 * z.2) y

class RegInv₀ (k : Reg) (Y : Type*) [TopologicalSpace Y] [Plots Y] [Zero Y] [Inv Y] : Prop where
  regAt_inv {y : Y} : y ≠ 0 → RegAt k Inv.inv y

class RegSMul (k : Reg) (R Y : Type*) [TopologicalSpace R] [Plots R]
    [TopologicalSpace Y] [Plots Y] [SMul R Y] : Prop where
  regAt_smul {y : R × Y} : RegAt k (fun z => z.1 • z.2) y

variable {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {x : X}

namespace RegAt

variable {f g : X → Y}

protected lemma add [Add Y] [RegAdd k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x + g x) x :=
  RegAdd.regAt_add.comp (hf.prodMk hg)

protected lemma neg [Neg Y] [RegNeg k Y] (hf : RegAt k f x) :
    RegAt k (fun x => - f x) x :=
  RegNeg.regAt_neg.comp hf

protected lemma sub [AddGroup Y] [RegAdd k Y] [RegNeg k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

protected lemma mul [Mul Y] [RegMul k Y] (hf : RegAt k f x) (hg : RegAt k g x) :
    RegAt k (fun x => f x * g x) x :=
  RegMul.regAt_mul.comp (hf.prodMk hg)

protected lemma inv [Zero Y] [Inv Y] [RegInv₀ k Y] (hf : RegAt k f x) (h : f x ≠ 0) :
    RegAt k (fun x => (f x)⁻¹) x :=
  (RegInv₀.regAt_inv h).comp hf

protected lemma div [GroupWithZero Y] [RegMul k Y] [RegInv₀ k Y]
    (hf : RegAt k f x) (hg : RegAt k g x) (h : g x ≠ 0) :
    RegAt k (fun x => f x / g x) x := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

protected lemma pow [Monoid Y] [RegMul k Y] (hf : RegAt k f x) (n : ℕ) :
    RegAt k (fun x => f x ^ n) x := by
  induction n with
  | zero => simp only [pow_zero]; exact regAt_const
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

protected lemma smul {R : Type*} [TopologicalSpace R] [Plots R] [SMul R Y] [RegSMul k R Y]
    {c : X → R} (hc : RegAt k c x) (hf : RegAt k f x) :
    RegAt k (fun x => c x • f x) x :=
  RegSMul.regAt_smul.comp (hc.prodMk hf)

protected lemma sum [AddCommMonoid Y] [RegAdd k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∑ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

protected lemma prod [CommMonoid Y] [RegMul k Y]
    {I : Type*} {f : I → X → Y} {s : Finset I}
    (hf : ∀ i ∈ s, RegAt k (f i) x) :
    RegAt k (fun x => ∏ i ∈ s, f i x) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact regAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end RegAt

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Plots E]
  {A : Type*} [NormedRing A] [Plots A]

section Complex
variable [NormedSpace ℂ E] [IsHolModel E]
  [NormedAlgebra ℂ A] [NormedSpace ℝ A] [IsHolModel A]

instance : RegAdd k E where
  regAt_add := regAt_of_entire (contDiff_fst.add contDiff_snd)
    fun _ => analyticAt_fst.add analyticAt_snd

instance : RegNeg k E where
  regAt_neg := regAt_of_entire contDiff_id.neg fun _ => analyticAt_id.neg

instance : RegMul k A where
  regAt_mul := regAt_of_entire (contDiff_fst.mul contDiff_snd)
    fun _ => analyticAt_fst.mul analyticAt_snd

instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℂ A E] : RegSMul k A E where
  regAt_smul := regAt_of_entire (contDiff_fst.smul contDiff_snd)
    fun _ => analyticAt_fst.smul analyticAt_snd

end Complex

variable [IsSmoothModel E] [NormedAlgebra ℝ A] [IsSmoothModel A]

instance : RegAdd .smooth E where
  regAt_add := smoothAt_of_contDiff (contDiff_fst.add contDiff_snd)

instance : RegNeg .smooth E where
  regAt_neg := smoothAt_of_contDiff contDiff_id.neg

instance : RegMul .smooth A where
  regAt_mul := smoothAt_of_contDiff (contDiff_fst.mul contDiff_snd)

instance [Module A E] [IsBoundedSMul A E] [IsScalarTower ℝ A E] : RegSMul .smooth A E where
  regAt_smul := smoothAt_of_contDiff (contDiff_fst.smul contDiff_snd)

end

instance : RegInv₀ k ℂ where
  regAt_inv h := (holAt_of_analyticAt (analyticAt_inv h)).of_holAt

instance : RegAdd k ℝ where
  regAt_add := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_add]
    exact regAt_fst.ofReal.add regAt_snd.ofReal

instance : RegNeg k ℝ where
  regAt_neg := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_neg]
    exact regAt_id.ofReal.neg

instance : RegMul k ℝ where
  regAt_mul := by
    intro
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_mul]
    exact regAt_fst.ofReal.mul regAt_snd.ofReal

instance : RegInv₀ k ℝ where
  regAt_inv h := by
    rw [← regAt_ofReal_iff]
    simp only [Complex.ofReal_inv]
    exact regAt_id.ofReal.inv (Complex.ofReal_ne_zero.mpr h)

instance : RegSMul k ℝ ℝ where
  regAt_smul := RegMul.regAt_mul

instance (priority := 900) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] : RegSMul k ℝ E where
  regAt_smul := by
    intro y
    have h : RegAt k (fun z : ℝ × E => (z.1 : ℂ) • z.2) y := regAt_fst.ofReal.smul regAt_snd
    exact h.congr (Eventually.of_forall fun z => IsScalarTower.algebraMap_smul ℂ z.1 z.2)

lemma RegAt.re {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).re) x :=
  (smoothAt_clm Complex.reCLM).comp hf

lemma RegAt.im {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (f y).im) x :=
  (smoothAt_clm Complex.imCLM).comp hf

lemma RegAt.conj {f : X → ℂ} (hf : SmoothAt f x) :
    SmoothAt (fun y => (starRingEnd ℂ) (f y)) x :=
  (smoothAt_cle Complex.conjCLE).comp hf
end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Sol
section

/-!
# Plots of affine complex points
-/

section
noncomputable section

open Topology Filter OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [CommRing B] [Algebra R B]
  {ι : R →+* ℂ}
  {X : Type*} [TopologicalSpace X] [Plots X] {x : X} {k : Reg}

instance : Plots (Sol ι A) :=
  Plots.induced (fun y => (y : A → ℂ))

theorem regAt_coe_iff {f : X → Sol ι A} :
    RegAt k (fun x => (f x : A → ℂ)) x ↔ RegAt k f x :=
  (regAt_induced_iff _ isEmbedding.isInducing).symm

theorem regAt_iff {f : X → Sol ι A} :
    RegAt k f x ↔ ∀ᶠ y in 𝓝 x, ∀ a : A, RegAt k (fun x => f x a) y :=
  regAt_coe_iff.symm.trans regAt_pi'

theorem regOn_iff {f : X → Sol ι A} {s : Set X} (hs : IsOpen s) :
    RegOn k f s ↔ ∀ a : A, RegOn k (fun x => f x a) s :=
  ⟨fun h a _ hx => (regAt_iff.mp (h hx)).self_of_nhds a,
   fun h _ hx => regAt_iff.mpr <| (hs.eventually_mem hx).mono fun _ hy a => h a hy⟩

theorem regAt_apply (p : Sol ι A) (a : A) : RegAt k (fun y => y a) p :=
  (regAt_coe_iff.mpr regAt_id).apply a

theorem regAt_comp (p : Sol ι B) (f : A →ₐ[R] B) :
    RegAt k (fun y => y.comp f) p :=
  regAt_iff.mpr <| Eventually.of_forall fun _ a => regAt_apply _ (f a)

end OAI.NumberTheory.Transcendence.Sol

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
section

/-!
# Charts, complex manifolds

Charts are regular open incomplete homeomorphisms between plot spaces, regular in both directions.
A complex manifold here is a plot space locally admitting holomorphic charts to coordinate
spaces. We allow varying dimension; separation/countability assumptions, if needed, are separate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open scoped ContDiff

/-- Chart of regularity `k`. -/
structure RegChart (k : Reg) (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] extends OpenPartialHomeomorph X Y where
  regOn : RegOn k toOpenPartialHomeomorph source
  regOn_symm : RegOn k toOpenPartialHomeomorph.symm target

/-- Biholomorphic chart. -/
abbrev Chart (X Y : Type*) [TopologicalSpace X] [Plots X]
    [TopologicalSpace Y] [Plots Y] := RegChart .hol X Y

variable {k l : Reg}
  {X Y Z W : Type*}
  [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W]
  {x : X} {y : Y}

namespace RegChart
variable (e : RegChart k X Y)

abbrev coeFn : X → Y := e.toOpenPartialHomeomorph

instance : CoeFun (RegChart k X Y) fun _ => X → Y := ⟨coeFn⟩

/-- Inverse chart. -/
protected def symm : RegChart k Y X :=
  ⟨e.toOpenPartialHomeomorph.symm, e.regOn_symm, e.regOn⟩

@[simp] lemma symm_symm : e.symm.symm = e := rfl
@[simp] lemma symm_source : e.symm.source = e.target := rfl
@[simp] lemma symm_target : e.symm.target = e.source := rfl

@[simp] lemma coe_toOpenPartialHomeomorph : ⇑e.toOpenPartialHomeomorph = e := rfl

@[simp] lemma coe_toOpenPartialHomeomorph_symm : ⇑e.toOpenPartialHomeomorph.symm = e.symm := rfl

@[simp] lemma map_source (hx : x ∈ e.source) : e x ∈ e.target := e.map_source' hx
@[simp] lemma map_target (hy : y ∈ e.target) : e.symm y ∈ e.source := e.map_target' hy
@[simp] lemma left_inv (hx : x ∈ e.source) : e.symm (e x) = x := e.left_inv' hx
@[simp] lemma right_inv (hy : y ∈ e.target) : e (e.symm y) = y := e.right_inv' hy

lemma eventually_left_inv (hx : x ∈ e.source) : ∀ᶠ z in 𝓝 x, e.symm (e z) = z :=
  (e.open_source.eventually_mem hx).mono fun _ hz => e.left_inv hz

lemma eventually_right_inv (hy : y ∈ e.target) : ∀ᶠ z in 𝓝 y, e (e.symm z) = z :=
  e.symm.eventually_left_inv hy

lemma regAt (hx : x ∈ e.source) : RegAt k (fun x => e x) x := e.regOn hx

lemma symm_regAt (hy : y ∈ e.target) : RegAt k (fun y => e.symm y) y :=
  e.symm.regAt hy

lemma smoothAt (hx : x ∈ e.source) : SmoothAt e x := (e.regAt hx).smoothAt

protected lemma continuousAt (hx : x ∈ e.source) : ContinuousAt e x :=
  (e.regAt hx).continuousAt

lemma map_nhds_eq (hx : x ∈ e.source) : Filter.map e (𝓝 x) = 𝓝 (e x) :=
  e.toOpenPartialHomeomorph.map_nhds_eq hx

lemma regAt_comp_iff (le : l ≤ k) (hx : x ∈ e.source) {g : Y → Z} :
    RegAt l (g ∘ e) x ↔ RegAt l g (e x) := by
  refine ⟨fun h => ?_, fun h => h.comp ((e.regAt hx).mono le)⟩
  have he := e.map_source hx
  have h' : RegAt l (g ∘ e) (e.symm (e x)) := (e.left_inv hx).symm ▸ h
  exact (h'.comp ((e.symm_regAt he).mono le)).congr
    ((e.eventually_right_inv he).mono fun _ hy => congrArg g hy)

lemma regAt_postcomp_iff (le : l ≤ k) {f : Z → X} {z : Z}
    (h : ∀ᶠ w in 𝓝 z, f w ∈ e.source) :
    RegAt l (e ∘ f) z ↔ RegAt l f z :=
  ⟨fun hf => (((e.symm_regAt (e.map_source h.self_of_nhds)).mono le).comp (f := e ∘ f) hf).congr
      (h.mono fun _ hw => e.left_inv hw),
    fun hf => ((e.regAt h.self_of_nhds).mono le).comp hf⟩

/-- Lower regularity. -/
def ofLE (le : l ≤ k) : RegChart l X Y :=
  ⟨e.toOpenPartialHomeomorph, e.regOn.of_le le, e.regOn_symm.of_le le⟩

@[simp] lemma ofLE_source (le : l ≤ k) : (e.ofLE le).source = e.source := rfl
@[simp] lemma ofLE_target (le : l ≤ k) : (e.ofLE le).target = e.target := rfl
@[simp] lemma coe_ofLE (le : l ≤ k) : ⇑(e.ofLE le) = e := rfl
@[simp] lemma coe_ofLE_symm (le : l ≤ k) : ⇑(e.ofLE le).symm = e.symm := rfl

section
variable (k X)

/-- Identity chart. -/
protected def refl : RegChart k X X :=
  ⟨.refl _, regOn_id, regOn_id⟩

@[simp] lemma refl_source : (RegChart.refl k X).source = univ := rfl
@[simp] lemma refl_target : (RegChart.refl k X).target = univ := rfl
@[simp] lemma refl_symm : (RegChart.refl k X).symm = RegChart.refl k X := rfl
@[simp] lemma coe_refl : ⇑(RegChart.refl k X) = id := rfl

end

section
variable (e' : RegChart k Y Z)

/-- Compose charts. -/
protected def trans : RegChart k X Z where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.trans e'.toOpenPartialHomeomorph
  regOn := by
    rw [OpenPartialHomeomorph.trans_source]
    exact fun _ hx => (e'.regAt hx.2).comp (e.regAt hx.1)
  regOn_symm := by
    rw [OpenPartialHomeomorph.trans_target]
    exact fun _ hz => (e.symm_regAt hz.2).comp (e'.symm_regAt hz.1)

@[simp] lemma trans_source : (e.trans e').source = e.source ∩ e ⁻¹' e'.source :=
  OpenPartialHomeomorph.trans_source _ _

@[simp] lemma trans_target : (e.trans e').target = e'.target ∩ e'.symm ⁻¹' e.target :=
  OpenPartialHomeomorph.trans_target _ _

@[simp] lemma coe_trans : ⇑(e.trans e') = e' ∘ e := rfl
@[simp] lemma coe_trans_symm : ⇑(e.trans e').symm = e.symm ∘ e'.symm := rfl

end

section
variable (s : Set X)

/-- Restrict to the interior of a set. -/
protected def restr : RegChart k X Y where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.restr s
  regOn := by
    rw [OpenPartialHomeomorph.restr_source]
    exact e.regOn.mono inter_subset_left
  regOn_symm := by
    rw [OpenPartialHomeomorph.restr_target]
    exact e.regOn_symm.mono inter_subset_left

@[simp] lemma restr_source : (e.restr s).source = e.source ∩ interior s :=
  OpenPartialHomeomorph.restr_source _ _

@[simp] lemma restr_target : (e.restr s).target = e.target ∩ e.symm ⁻¹' interior s :=
  OpenPartialHomeomorph.restr_target _ _

@[simp] lemma coe_restr : ⇑(e.restr s) = e := rfl
@[simp] lemma coe_restr_symm : ⇑(e.restr s).symm = e.symm := rfl

end

section
variable (e' : RegChart k Z W)

/-- Product charts. -/
protected def prod : RegChart k (X × Z) (Y × W) where
  toOpenPartialHomeomorph := e.toOpenPartialHomeomorph.prod e'.toOpenPartialHomeomorph
  regOn _ h := ((e.regAt h.1).comp regAt_fst).prodMk ((e'.regAt h.2).comp regAt_snd)
  regOn_symm _ h := ((e.symm_regAt h.1).comp regAt_fst).prodMk ((e'.symm_regAt h.2).comp regAt_snd)

@[simp] lemma prod_source : (e.prod e').source = e.source ×ˢ e'.source := rfl
@[simp] lemma prod_target : (e.prod e').target = e.target ×ˢ e'.target := rfl

@[simp] lemma prod_apply (x : X × Z) : e.prod e' x = (e x.1, e' x.2) := rfl
@[simp] lemma prod_symm_apply (y : Y × W) :
    (e.prod e').symm y = (e.symm y.1, e'.symm y.2) := rfl

end

section
variable (h : X ≃ₜ Y) (h₁ : ∀ x, RegAt k h x) (h₂ : ∀ y, RegAt k h.symm y)

/-- View a global homeomorphism as a chart. -/
def ofHomeomorph : RegChart k X Y :=
  ⟨h.toOpenPartialHomeomorph, fun _ _ => h₁ _, fun _ _ => h₂ _⟩

@[simp] lemma ofHomeomorph_source : (ofHomeomorph h h₁ h₂).source = univ := rfl
@[simp] lemma ofHomeomorph_target : (ofHomeomorph h h₁ h₂).target = univ := rfl
@[simp] lemma coe_ofHomeomorph : ⇑(ofHomeomorph h h₁ h₂) = h := rfl
@[simp] lemma coe_ofHomeomorph_symm : ⇑(ofHomeomorph h h₁ h₂).symm = h.symm := rfl

end

end RegChart

section
variable (e : PartialEquiv X Y) (hs : IsOpen e.source) (ht : IsOpen e.target)
  (hf : RegOn k e e.source) (hg : RegOn k e.symm e.target)

/-- Constructor starting from a incomplete equivalence. -/
def RegChart.ofPartialEquiv : RegChart k X Y where
  toPartialEquiv := e
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn
  open_source := hs
  open_target := ht
  regOn := hf
  regOn_symm := hg

end

section
variable (s : Set X) (hs : s.Nonempty)

/-- Subtype inclusion is a chart on the interior. -/
def Chart.subtype : Chart s X := by
  classical
  let g : X → s := fun x => if h : x ∈ s then ⟨x,h⟩ else ⟨_,hs.some_mem⟩
  have hg : ∀ x ∈ interior s, (g x : X) = x :=
    fun x hx => by simp [g, interior_subset hx]
  let e : PartialEquiv s X := {
    toFun := Subtype.val
    invFun := g
    source := Subtype.val ⁻¹' interior s
    target := interior s
    map_source' := fun _ hx => hx
    map_target' := fun x hx => show (g x : X) ∈ interior s by rwa [hg x hx]
    left_inv' := fun _ hx => Subtype.ext (hg _ hx)
    right_inv' := fun _ hx => hg _ hx
  }
  exact RegChart.ofPartialEquiv e (isOpen_interior.preimage continuous_subtype_val)
    isOpen_interior (fun _ _ => regAt_subtype_val)
    (fun _ hx => regAt_subtype.mpr <| regAt_id.congr
      ((isOpen_interior.eventually_mem hx).mono fun _ hy => (hg _ hy).symm))

@[simp] lemma Chart.subtype_source : (Chart.subtype s hs).source = Subtype.val ⁻¹' interior s :=
  rfl

@[simp] lemma Chart.subtype_target : (Chart.subtype s hs).target = interior s := rfl

@[simp] lemma Chart.coe_subtype : ⇑(Chart.subtype s hs) = Subtype.val := rfl

end

lemma regAt_restrict {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) {f : X → Y} :
    RegAt k (s.domRestrict f) x ↔ RegAt k f (x : X) :=
  (Chart.subtype s ⟨_,x.2⟩).regAt_comp_iff (g := f) (x := x) (Reg.le_hol k)
    (mem_interior_iff_mem_nhds.mpr hs)

/-! ## Building plots and charts using an atlas -/

namespace Plots
variable {A : Type*} [TopologicalSpace A] {I : Type*} {T : I → Type*}
  [∀ i, TopologicalSpace (T i)] [∀ i, Plots (T i)]
  (e : ∀ i, OpenPartialHomeomorph A (T i))

/-- Initial structure for an atlas. -/
abbrev ofAtlas : Plots A :=
  initial (fun i => e i) (fun i => (e i).source)

/-- The charts from an atlas are charts in our sense if all transition functions are regular. -/
def chartOfAtlas
    (h : ∀ i j, RegOn k ((e j) ∘ (e i).symm)
      ((e i).target ∩ (e i).symm ⁻¹' (e j).source))
    (i : I) : letI := ofAtlas e; RegChart k A (T i) := by
  letI := ofAtlas e
  refine ⟨e i, ?_, ?_⟩
  · exact regOn_initial (fun j => e j) (fun j => (e j).source) i
      (e i).open_source (e i).continuousOn
  · intro y hy
    exact regAt_initial (fun j => e j) (fun j => (e j).source)
      (((e i).open_target.eventually_mem hy).mono fun _ hz =>
        ⟨(e i).symm.continuousAt hz, fun j hj => h i j ⟨hz,hj⟩⟩)

end Plots

/-! ## Differentials of charts between vector spaces -/

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [Plots E] [Plots F]

namespace RegChart

section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  (e : RegChart k E F) {x : E}

lemma leftInverse_fderiv (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) :
    Function.LeftInverse (fderiv 𝕜 e.symm (e x)) (fderiv 𝕜 e x) := by
  have h := (hg.hasFDerivAt.comp x hf.hasFDerivAt).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inv hx))
  exact fun v => DFunLike.congr_fun h v

/-- Chart differential (given differentiability on both sides). -/
def fderivEquivOf (hx : x ∈ e.source)
    (hf : DifferentiableAt 𝕜 e x) (hg : DifferentiableAt 𝕜 e.symm (e x)) : E ≃L[𝕜] F :=
  .equivOfInverse (fderiv 𝕜 e x) (fderiv 𝕜 e.symm (e x))
    (e.leftInverse_fderiv hx hf hg)
    (by simpa only [Function.RightInverse, symm_symm, e.left_inv hx] using
      e.symm.leftInverse_fderiv (e.map_source hx) hg (by simpa [e.left_inv hx] using hf))

end

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {x : E}

section
variable [IsSmoothModel E] [IsSmoothModel F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (e : RegChart k E F)

/-- Real differential as an equivalence. -/
def fderivEquiv (hx : x ∈ e.source) : E ≃L[ℝ] F :=
  e.fderivEquivOf hx (e.regAt hx).differentiableAt
    (e.symm_regAt (e.map_source hx)).differentiableAt

lemma fderivEquiv_eq (hx : x ∈ e.source) :
    (e.fderivEquiv hx).toContinuousLinearMap = fderiv ℝ e x := rfl

end

variable [NormedSpace ℂ E] [NormedSpace ℂ F] [IsHolModel E] [IsHolModel F]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (e : Chart E F)

/-- Complex differential as an equivalence. -/
def fderivEquivC (hx : x ∈ e.source) : E ≃L[ℂ] F :=
  e.fderivEquivOf hx (e.regAt hx).analyticAt.differentiableAt
    (e.symm_regAt (e.map_source hx)).analyticAt.differentiableAt

lemma fderivEquivC_eq (hx : x ∈ e.source) :
    (e.fderivEquivC hx).toContinuousLinearMap = fderiv ℂ e x := rfl

end RegChart

namespace Chart

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℂ E] [NormedSpace ℂ F]
  [IsHolModel E] [IsHolModel F] (L : E ≃L[ℂ] F)

/-- Chart from a complex linear equivalence. -/
def ofCLE : Chart E F :=
  RegChart.ofHomeomorph L.toHomeomorph (fun _ => regAt_cle L) (fun _ => regAt_cle L.symm)

@[simp] lemma ofCLE_source : (ofCLE L).source = univ := rfl
@[simp] lemma ofCLE_target : (ofCLE L).target = univ := rfl
@[simp] lemma coe_ofCLE : ⇑(ofCLE L) = L := rfl
@[simp] lemma coe_ofCLE_symm : ⇑(ofCLE L).symm = L.symm := rfl

end Chart

end

/-! ## Complex manifolds -/

/-- Locally a complex manifold of dimension `n` at `x`. -/
def HasDim (x : X) (n : ℕ) : Prop :=
  ∃ e : Chart X (Cn n), x ∈ e.source

/-- Complex manifold (not necessarily pure dimensional, Hausdorff or second countable). -/
class CManifold (X : Type*) [TopologicalSpace X] [Plots X] : Prop where
  exists_dim (x : X) : ∃ n, HasDim x n

/-- Pure complex manifold of dimension `n`. -/
def PureDim (X : Type*) [TopologicalSpace X] [Plots X] (n : ℕ) : Prop :=
  ∀ x : X, HasDim x n

/-- Dimension at `x`, with junk value off the manifold locus. -/
def cdim (x : X) : ℕ :=
  open scoped Classical in
  if h : ∃ n, HasDim x n then h.choose else 0

variable {n m : ℕ}

lemma PureDim.cManifold (h : PureDim X n) : CManifold X :=
  ⟨fun x => ⟨n, h x⟩⟩

lemma HasDim.eventually (h : HasDim x n) : ∀ᶠ z in 𝓝 x, HasDim z n := by
  obtain ⟨e,hx⟩ := h
  exact (e.open_source.eventually_mem hx).mono fun _ hz => ⟨e,hz⟩

lemma RegChart.hasDim_iff (e : Chart X Y) (hx : x ∈ e.source) :
    HasDim (e x) n ↔ HasDim x n := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e.trans f, ?_⟩
    rw [e.trans_source]
    exact ⟨hx,hf⟩
  · rintro ⟨f,hf⟩
    refine ⟨e.symm.trans f, ?_⟩
    rw [RegChart.trans_source]
    exact ⟨e.map_source hx, mem_preimage.mpr (by rwa [e.left_inv hx])⟩

lemma HasDim.unique (hn : HasDim x n) (hm : HasDim x m) : n = m := by
  obtain ⟨e,hx⟩ := hn
  obtain ⟨f,hf⟩ := (e.hasDim_iff hx).mpr hm
  simpa only [Cn, Module.finrank_pi, Fintype.card_fin] using
    (f.fderivEquivC hf).toLinearEquiv.finrank_eq

lemma HasDim.cdim_eq (h : HasDim x n) : cdim x = n := by
  have he : ∃ n, HasDim x n := ⟨n,h⟩
  rw [cdim, dite_eq_left he]
  exact he.choose_spec.unique h

lemma hasDim_cdim [CManifold X] (x : X) : HasDim x (cdim x) := by
  obtain ⟨n,hn⟩ := CManifold.exists_dim x
  rwa [hn.cdim_eq]

lemma cdim_eventually [CManifold X] (x : X) : ∀ᶠ z in 𝓝 x, cdim z = cdim x :=
  (hasDim_cdim x).eventually.mono fun _ hz => hz.cdim_eq

lemma hasDim_iff [CManifold X] : HasDim x n ↔ cdim x = n :=
  ⟨HasDim.cdim_eq, fun h => h ▸ hasDim_cdim x⟩

section Model
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

lemma pureDim_model : PureDim E (Module.finrank ℂ E) :=
  fun x => ⟨Chart.ofCLE (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv, mem_univ x⟩

instance (priority := 100) : CManifold E :=
  (pureDim_model E).cManifold

lemma cdim_model (x : E) : cdim x = Module.finrank ℂ E := (pureDim_model E x).cdim_eq

end Model

lemma pureDim_cn (n : ℕ) : PureDim (Cn n) n :=
  fun x => ⟨RegChart.refl _ _, mem_univ x⟩

lemma pureDim_complex : PureDim ℂ 1 := by simpa using pureDim_model ℂ

lemma HasDim.prod (hx : HasDim x n) (hy : HasDim y m) : HasDim (x,y) (n+m) := by
  obtain ⟨e,hx⟩ := hx
  obtain ⟨f,hy⟩ := hy
  apply ((e.prod f).hasDim_iff (x := (x,y)) ⟨hx,hy⟩).mp
  have hd : PureDim (Cn n × Cn m) (n + m) := by
    simpa only [Cn, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using
      pureDim_model (Cn n × Cn m)
  exact hd _

lemma PureDim.prod (h : PureDim X n) (h' : PureDim Y m) : PureDim (X × Y) (n+m) :=
  fun z => (h z.1).prod (h' z.2)

instance [CManifold X] [CManifold Y] : CManifold (X × Y) :=
  ⟨fun z => ⟨_, (hasDim_cdim z.1).prod (hasDim_cdim z.2)⟩⟩

lemma cdim_prod [CManifold X] [CManifold Y] (z : X × Y) :
    cdim z = cdim z.1 + cdim z.2 :=
  ((hasDim_cdim z.1).prod (hasDim_cdim z.2)).cdim_eq

lemma hasDim_subtype {s : Set X} {x : s} (hs : s ∈ 𝓝 (x : X)) :
    HasDim x n ↔ HasDim (x : X) n :=
  ((Chart.subtype s ⟨_,x.2⟩).hasDim_iff (x := x) (mem_interior_iff_mem_nhds.mpr hs)).symm

lemma PureDim.subtype (h : PureDim X n) {s : Set X} (hs : IsOpen s) : PureDim s n :=
  fun x => (hasDim_subtype (hs.mem_nhds x.2)).mpr (h x)

lemma cManifold_subtype [CManifold X] {s : Set X} (hs : IsOpen s) : CManifold s :=
  ⟨fun x => ⟨_, (hasDim_subtype (hs.mem_nhds x.2)).mpr (hasDim_cdim _)⟩⟩

instance [CManifold X] (s : TopologicalSpace.Opens X) : CManifold s :=
  cManifold_subtype s.isOpen

end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Basic
section

/-!
# The topology on complex points

We put on `X.pt ℂ` (for every scheme `X`, considered absolutely) the final topology from
all affine test schemes mapping to X. For an affine test `Sp R` we use the usual topology
of pointwise convergence. Thus functoriality doesn't require any finiteness hypotheses.

In particular we have the relative complex point space `π.An s`, the fiber over
`s : S.pt ℂ` in case of a scheme `π : X ⟶ S`, with its subspace topology.
-/

section

noncomputable section

open CategoryTheory Topology

namespace AlgebraicGeometry

variable {X Y Z S S' : Scheme.{0}}

namespace Scheme.pt

/-- Auxiliary: pointwise convergence for affine scheme points. -/
abbrev affineComplexTopology (R : Type) [CommRing R] : TopologicalSpace ((Sp R).pt ℂ) :=
  .induced (fun x => (x.toRingHom : R → ℂ)) inferInstance

/-- The analytic topology on complex points. -/
instance complexTopology : TopologicalSpace (X.pt ℂ) :=
  ⨆ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X),
    .coinduced g.pt (affineComplexTopology R)

private theorem isOpen_aux_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X),
      IsOpen[affineComplexTopology R] (g.pt ⁻¹' t) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem complexTopology_affine (R : Type) [CommRing R] :
    (complexTopology (X := Sp R)) = affineComplexTopology R := by
  ext t
  rw [isOpen_aux_iff]
  constructor
  · intro h
    have hid : (Scheme.Hom.pt (𝟙 (Sp R)) : (Sp R).pt ℂ → _) = id := funext pt_id
    simpa only [hid, Set.preimage_id] using h R (𝟙 _)
  · intro ht A inst g
    let := affineComplexTopology A
    let := affineComplexTopology R
    suffices Continuous[affineComplexTopology A, affineComplexTopology R] g.pt from
      ht.preimage this
    rw [affineComplexTopology, affineComplexTopology, continuous_induced_rng]
    rw [← Sp.map_pre g]
    simp only [Function.comp_def, Sp.map_pt, Sp.toRingHom_pt, continuous_pi_iff]
    intro r
    exact (continuous_apply (Sp.pre g r)).comp continuous_induced_dom

theorem isOpen_complex_iff {t : Set (X.pt ℂ)} :
    IsOpen t ↔ ∀ (R : Type) [CommRing R] (g : Sp R ⟶ X), IsOpen (g.pt ⁻¹' t) := by
  rw [isOpen_aux_iff]
  apply forall_congr' fun R => forall_congr' fun _ => forall_congr' fun g => ?_
  rw [← complexTopology_affine]

end Scheme.pt

theorem Scheme.Hom.continuous_pt (f : X ⟶ Y) : Continuous (f.pt : X.pt ℂ → _) := by
  refine continuous_def.2 fun t ht => Scheme.pt.isOpen_complex_iff.mpr fun R _ g => ?_
  have h : f.pt ∘ g.pt = ((g ≫ f).pt : (Sp R).pt ℂ → _) :=
    funext fun x => (pt.pt_comp g f x).symm
  rw [← Set.preimage_comp, h]
  exact Scheme.pt.isOpen_complex_iff.mp ht R (g ≫ f)

namespace Sp

variable (R : Type) [CommRing R]

theorem isEmbedding_toRingHom : IsEmbedding
    (fun x : (Sp R).pt ℂ => (x.toRingHom : R → ℂ)) := by
  refine ⟨⟨Scheme.pt.complexTopology_affine R⟩, fun x y h => ?_⟩
  exact Sp.ptEquiv.injective (DFunLike.coe_injective h)

theorem continuous_toRingHom_apply (r : R) :
    Continuous (fun x : (Sp R).pt ℂ => x.toRingHom r) :=
  (continuous_apply _).comp (isEmbedding_toRingHom R).continuous

variable {R}

theorem continuous_toRingHom {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ}
    (h : Continuous x) (r : R) : Continuous (fun t => (x t).toRingHom r) :=
  (continuous_toRingHom_apply R r).comp h

theorem continuous_point_iff {T : Type*} [TopologicalSpace T] {x : T → (Sp R).pt ℂ} :
    Continuous x ↔ ∀ r : R, Continuous (fun t => (x t).toRingHom r) :=
  (isEmbedding_toRingHom R).continuous_iff.trans continuous_pi_iff

theorem continuous_pt_iff {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ} :
    Continuous (fun t => pt (x t)) ↔ ∀ r : R, Continuous (fun t => x t r) := by
  rw [continuous_point_iff]
  simp only [toRingHom_pt]

theorem continuous_pt {T : Type*} [TopologicalSpace T] {x : T → R →+* ℂ}
    (h : ∀ r : R, Continuous (fun t => x t r)) : Continuous (fun t => pt (x t)) :=
  continuous_pt_iff.mpr h

end Sp

namespace Scheme.Hom

/-- The analytic space of complex points above `s`. -/
abbrev An (π : X ⟶ S) (s : S.pt ℂ) : Type := {x : X.pt ℂ // π.pt x = s}

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

/-- Induced map on analytifications; `an` and `anSq` are common specializations. -/
def anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') : π.An s → π'.An s' :=
  fun x => ⟨f.pt x.1, h x⟩

section Square

variable {π' : Y ⟶ S'} {s' : S'.pt ℂ}
  (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s')

@[simp] 
theorem anOf_val (x : π.An s) : (f.anOf h x).1 = f.pt x.1 := rfl

theorem continuous_anOf : Continuous (f.anOf h) :=
  (f.continuous_pt.comp continuous_subtype_val).subtype_mk _

variable (k : S ⟶ S') (w : f ≫ π' = π ≫ k) (hs : k.pt s = s')

/-- Map on analytifications induced by a commutative square. -/
def anSq (w : f ≫ π' = π ≫ k) (hs : k.pt s = s') : π.An s → π'.An s' :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, pt.pt_comp, x.2, hs])

@[simp] 
theorem anSq_val (x : π.An s) : (f.anSq k w hs x).1 = f.pt x.1 := rfl

theorem continuous_anSq : Continuous (f.anSq k w hs) :=
  f.continuous_anOf _

end Square

section Triangle

variable {π' : Y ⟶ S} (w : f ≫ π' = π)

/-- Map on analytifications for an S-morphism. -/
def an (w : f ≫ π' = π) : π.An s → π'.An s :=
  f.anOf (fun x => by rw [← pt.pt_comp, w, x.2])

@[simp] 
theorem an_val (x : π.An s) : (f.an w x).1 = f.pt x.1 := rfl

theorem continuous_an : Continuous (f.an (s := s) w) :=
  f.continuous_anOf _

theorem an_id (h : 𝟙 X ≫ π = π) :
    an (𝟙 X) (s := s) h = id :=
  funext fun _ => Subtype.ext (pt.pt_id _)

theorem an_comp {π'' : Z ⟶ S} (g : Y ⟶ Z) (w' : g ≫ π'' = π') :
    (f ≫ g).an (π := π) (π' := π'') (s := s)
        (by rw [Category.assoc, w', w]) = (g.an w') ∘ (f.an w) :=
  funext fun _ => Subtype.ext (pt.pt_comp _ _ _)

end Triangle

end Scheme.Hom

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Plots
section

/-!
# Smooth and holomorphic plots on complex points

The absolute topology on complex points has an enhancement with smooth and
holomorphic plots. Like the topology this is functorial and final for maps
from affine tests `Sp R`. On an affine test one considers all the coordinates
from the ring. It induces plots on each relative complex point space
`π.An s` by the usual subtype instance.

On singular and nonreduced varieties this captures maps **from** manifolds.
Do not expect functions regular on plots to be the correct structure sheaf.
-/

section

noncomputable section

open CategoryTheory Filter Topology OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X Y S S' : Scheme.{0}} {k : Reg}

namespace Scheme.pt

instance complexPlots : Plots (X.pt ℂ) where
  PlotAt k _ p t :=
    ∃ (R : Type) (_ : CommRing R) (g : Sp R ⟶ X) (q : _ → (Sp R).pt ℂ),
      p =ᶠ[𝓝 t] g.pt ∘ q ∧
      OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun z => ((q z).toRingHom : R → ℂ)) t
  congr := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ e
    exact ⟨R, i, g, q, e.symm.trans h, hq⟩
  eventually := by
    rintro _ _ _ _ ⟨R, i, g, q, h, hq⟩
    filter_upwards [eventually_eventually_nhds.mpr h, hq.eventually] with _ e a
    exact ⟨R, i, g, q, e, a⟩
  continuousAt := by
    rintro _ _ _ t ⟨R, i, g, q, h, hq⟩
    have hc : ContinuousAt q t :=
      (Sp.isEmbedding_toRingHom R).continuousAt_iff.mpr hq.continuousAt
    exact (g.continuous_pt.continuousAt.comp hc).congr h.symm
  const := by
    intro _ _ _ c
    refine ⟨ℂ, inferInstance, c.hom, fun _ => ⟨𝟙 _⟩, .of_forall fun _ => ?_, regAt_const⟩
    exact Scheme.pt.ext (Category.id_comp _).symm
  mono := by
    rintro _ _ _ _ _ ⟨R, i, g, q, h, hq⟩ he
    exact ⟨R, i, g, q, h, hq.mono he⟩
  precomp := by
    rintro _ _ _ _ v _ ⟨R, i, g, q, h, hq⟩ hv
    exact ⟨R, i, g, q ∘ v, hv.continuousAt.tendsto.eventually h,
      hq.comp hv.regAt⟩

end Scheme.pt

namespace Scheme.Hom

theorem regAt_pt (f : X ⟶ Y) (x : X.pt ℂ) : OAI.NumberTheory.Transcendence.Analytic.RegAt k f.pt x := by
  refine Eventually.of_forall fun _ => ⟨f.continuous_pt.continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨R, i, g, q, h, hq⟩
  refine ⟨R, i, g ≫ f, q, ?_, hq⟩
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply, Function.comp_apply, pt.pt_comp]

variable (f : X ⟶ Y) {π : X ⟶ S} {s : S.pt ℂ}

theorem regAt_anOf {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (h : ∀ x : π.An s, π'.pt (f.pt x.1) = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anOf h) x :=
  regAt_subtype.mpr ((f.regAt_pt _).comp regAt_subtype_val)

theorem regAt_anSq {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : S ⟶ S') (w : f ≫ π' = π ≫ g) (hs : g.pt s = s') (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.anSq g w hs) x := f.regAt_anOf _ x

theorem regAt_an {π' : Y ⟶ S} (w : f ≫ π' = π) (x : π.An s) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (f.an w) x := f.regAt_anOf _ x

end Scheme.Hom

namespace Sp

variable {R : Type} [CommRing R]

theorem regAt_toRingHom_apply (x : (Sp R).pt ℂ) (r : R) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.toRingHom r) x := by
  refine Eventually.of_forall fun _ => ⟨(continuous_toRingHom_apply R r).continuousAt, ?_⟩
  rintro _ _ _ _ _ _ ⟨A, i, g, q, h, hq⟩
  refine (hq.apply (Sp.pre g r)).plotAt.congr ?_
  filter_upwards [h] with z hz
  rw [Function.comp_apply, hz, Function.comp_apply]
  conv_rhs => rw [← Sp.map_pre g, Sp.map_pt, Sp.toRingHom_pt]
  rfl

theorem regAt_toRingHom (x : (Sp R).pt ℂ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => (y.toRingHom : R → ℂ)) x :=
  regAt_pi'.mpr (Eventually.of_forall fun _ _ => regAt_toRingHom_apply _ _)

variable {T : Type*} [TopologicalSpace T] [Plots T] {t : T}

theorem regAt_point_iff {x : T → (Sp R).pt ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k x t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => ((x t).toRingHom : R → ℂ)) t := by
  refine ⟨fun hx => (regAt_toRingHom _).comp hx, fun h => ?_⟩
  filter_upwards [h.eventually] with a ha
  refine ⟨(isEmbedding_toRingHom R).continuousAt_iff.mpr ha.continuousAt, ?_⟩
  rintro _ hk _ p _ rfl hp
  exact ⟨R, inferInstance, 𝟙 _, x ∘ p,
    .of_forall fun _ => (Scheme.pt.pt_id _).symm,
    (ha.mono hk).comp hp.regAt⟩

theorem regAt_pt_iff {x : T → R →+* ℂ} :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => Sp.pt (x t)) t ↔ OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun t => (x t : R → ℂ)) t := by
  rw [regAt_point_iff]
  simp only [Sp.toRingHom_pt]

theorem regOn_point_iff {s : Set T} (hs : IsOpen s) {x : T → (Sp R).pt ℂ} :
    RegOn k x s ↔ ∀ r : R, RegOn k (fun t => (x t).toRingHom r) s := by
  simp only [RegOn, regAt_point_iff, regAt_pi']
  exact ⟨fun h r _ ht => (h ht).self_of_nhds r,
    fun h _ ht => (hs.eventually_mem ht).mono fun _ hu r => h r hu⟩

theorem regOn_pt_iff {s : Set T} (hs : IsOpen s) {x : T → R →+* ℂ} :
    RegOn k (fun t => Sp.pt (x t)) s ↔ ∀ r : R, RegOn k (fun t => x t r) s := by
  rw [regOn_point_iff hs]
  simp only [Sp.toRingHom_pt]

end Sp

end AlgebraicGeometry

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Polynomial
section

/-! # Plot regularity of polynomial evaluation -/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

variable {k : Reg} {T : Type*} [TopologicalSpace T] [Plots T] {t : T}
  {R σ : Type*} [CommRing R]

namespace RegAt

theorem mvEval (P : MvPolynomial σ ℂ) {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => P.eval (v x)) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval_C]; exact regAt_const
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact hP.mul (hv.apply i)

theorem mvEval₂Hom (P : MvPolynomial σ R)
    {f : T → R →+* ℂ} (hf : ∀ r, RegAt k (fun x => f x r) t)
    {v : T → σ → ℂ} (hv : ∀ i, RegAt k (fun x => v x i) t) :
    RegAt k (fun x => MvPolynomial.eval₂Hom (f x) (v x) P) t := by
  induction P using MvPolynomial.induction_on with
  | C => simp only [MvPolynomial.eval₂Hom_C]; exact hf _
  | add P Q hP hQ => simp only [map_add]; exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact hP.mul (hv i)

end RegAt

open AlgebraicGeometry

theorem regAt_pt_mvEval₂Hom {R σ : Type} [CommRing R]
    {f : T → R →+* ℂ} {v : T → σ → ℂ}
    (hf : RegAt k (fun x => (f x : R → ℂ)) t) (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval₂Hom (f x) (v x))) t := by
  rw [Sp.regAt_pt_iff, regAt_pi']
  filter_upwards [hf.eventually, hv.eventually] with _ hf hv P
  exact RegAt.mvEval₂Hom P (fun r => hf.apply r) (fun i => hv.apply i)

theorem RegAt.pt_mvEval {σ : Type} {v : T → σ → ℂ} (hv : RegAt k v t) :
    RegAt k (fun x => Sp.pt (MvPolynomial.eval (v x))) t :=
  regAt_pt_mvEval₂Hom regAt_const hv

end OAI.NumberTheory.Transcendence.Analytic

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.SolEquiv
section

/-!
# The solution space as a fiber of a map on scheme points
-/

section

noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.Sol

universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] {ι : R →+* C}

/-- The point of Sp A induced by a solution. -/
def pt (x : Sol ι A) : (Sp A).pt C := Sp.pt x.toRingHom

@[simp] 
theorem toRingHom_pt (x : Sol ι A) : x.pt.toRingHom = x.toRingHom :=
  Sp.toRingHom_pt _

theorem pt_over (x : Sol ι A) : (Sp.map (algebraMap R A)).pt x.pt = Sp.pt ι := by
  have h : x.toRingHom.comp (algebraMap R A) = ι := RingHom.ext x.commutes
  rw [Sp.map_pt, toRingHom_pt, h]

@[simp] 
theorem pt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).pt = x.pt.map σ :=
  (Sp.pt_map x.toRingHom σ).symm

theorem pt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).pt = (Sp.map f.toRingHom).pt x.pt := by
  rw [Sp.map_pt, toRingHom_pt]
  rfl

theorem pt_injective : Function.Injective (pt : Sol ι A → _) := by
  intro x y h
  have he : x.toRingHom = y.toRingHom := by rw [← toRingHom_pt, h, toRingHom_pt]
  exact Sol.ext fun a => DFunLike.congr_fun he a

/-- Solution associated to a point over ι. -/
def ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    Sol ι A where
  toRingHom := x.toRingHom
  commutes' := by
    have he := congrArg Scheme.pt.toRingHom h
    rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt] at he
    exact fun r => DFunLike.congr_fun he r

@[simp] 
theorem ofPt_apply (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) (a : A) :
    ofPt x h a = x.toRingHom a := rfl

@[simp] 
theorem pt_ofPt (x : (Sp A).pt C) (h : (Sp.map (algebraMap R A)).pt x = Sp.pt ι) :
    (ofPt x h).pt = x := Sp.pt_toRingHom x

@[simp] 
theorem ofPt_pt (x : Sol ι A) : ofPt x.pt x.pt_over = x :=
  pt_injective (pt_ofPt _ _)

def ptEquiv (ι : R →+* C) (A : Type u) [CommRing A] [Algebra R A] :
    Sol ι A ≃ {x : (Sp A).pt C // (Sp.map (algebraMap R A)).pt x = Sp.pt ι} where
  toFun x := ⟨x.pt, x.pt_over⟩
  invFun x := ofPt x.1 x.2
  left_inv := ofPt_pt
  right_inv _ := Subtype.ext (pt_ofPt _ _)

end OAI.NumberTheory.Transcendence.Sol

namespace OAI.NumberTheory.Transcendence.Sol

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : R →+* ℂ} {k : Reg}

theorem regAt_pt (x : Sol ι A) : RegAt k pt x :=
  Sp.regAt_pt_iff.mpr (regAt_coe_iff.mpr regAt_id)

theorem regAt_ptEquiv (x : Sol ι A) : RegAt k (ptEquiv ι A) x :=
  regAt_subtype.mpr (regAt_pt _)

theorem regAt_ptEquiv_symm
    (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptEquiv ι A).symm x :=
  regAt_coe_iff.mp ((Sp.regAt_toRingHom _).comp regAt_subtype_val)

/-- Analytic comparison between the solution space over ℂ and the relative point space. -/
def ptHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A] :
    Sol ι A ≃ₜ (Sp.map (algebraMap R A)).An (Sp.pt ι) where
  toEquiv := ptEquiv ι A
  continuous_toFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv (k := .hol) _).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ =>
    (regAt_ptEquiv_symm (k := .hol) _).continuousAt

theorem regAt_ptHomeo (x : Sol ι A) : RegAt k (ptHomeo ι A) x := regAt_ptEquiv _

theorem regAt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    RegAt k (ptHomeo ι A).symm x := regAt_ptEquiv_symm _

@[simp] 
theorem ptHomeo_apply_val (x : Sol ι A) :
    (ptHomeo ι A x).val = x.pt := rfl

@[simp] 
theorem pt_ptHomeo_symm (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) :
    ((ptHomeo ι A).symm x).pt = x.val :=
  pt_ofPt x.val x.property

@[simp] 
theorem ptHomeo_symm_apply_apply (x : (Sp.map (algebraMap R A)).An (Sp.pt ι)) (a : A) :
    (ptHomeo ι A).symm x a = x.val.toRingHom a := rfl

end OAI.NumberTheory.Transcendence.Sol

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Point.Cart
section

/-! # Product and base change for SFT schemes

Main objects and elementary API:

* `base S`: terminal; `prod A B`: product with `fst`, `snd`
* `Cart u A B`: cartesian arrow with respect to a morphism of bases `u`
* `baseChange` with chosen cartesian arrow `cart`
* `post`: change of base by postcomposing

We provide projected-product and cartesian-square calculations separately
from their pointwise counterparts (in further modules). In particular,
calculations without points may be done mainly with `simp` and the various
`ext` lemmas here.
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable {S T U V : Scheme.{u}} {A B C D E : SFT S}

/-! ## Terminal -/

abbrev base (S : Scheme.{u}) : SFT S := ⟨S, 𝟙 S⟩

def toBase (A : SFT S) : A ⟶ base S := ⟨A.π, Category.comp_id _⟩
@[simp] lemma toBase_hom : A.toBase.hom = A.π := rfl

lemma hom_base (f : A ⟶ base S) : f = A.toBase :=
  Hom.ext <| (Category.comp_id _).symm.trans f.over

instance : Subsingleton (A ⟶ base S) := ⟨fun f g => (hom_base f).trans (hom_base g).symm⟩

def isTerminal (S : Scheme.{u}) : IsTerminal (base S) :=
  .ofUniqueHom toBase (fun _ => hom_base)

/-! ## Product -/

def prod (A B : SFT S) : SFT S :=
  ⟨pullback A.π B.π, pullback.fst _ _ ≫ A.π⟩

def fst (A B : SFT S) : A.prod B ⟶ A :=
  ⟨pullback.fst _ _, rfl⟩

def snd (A B : SFT S) : A.prod B ⟶ B :=
  ⟨pullback.snd _ _, pullback.condition.symm⟩

theorem prod_pb (A B : SFT S) : IsPullback (fst A B).hom (snd A B).hom A.π B.π :=
  IsPullback.of_hasPullback A.π B.π

theorem prod_ext {f g : A ⟶ B.prod C} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  Hom.ext <| (prod_pb B C).hom_ext (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)

def pair (f : A ⟶ B) (g : A ⟶ C) : A ⟶ B.prod C :=
  ⟨(prod_pb B C).lift f.hom g.hom (by rw [f.over, g.over]), by rw [← (fst B C).over, (prod_pb B C).lift_fst_assoc, f.over]⟩

@[simp] theorem pair_fst (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ fst _ _ = f :=
  Hom.ext <| (prod_pb B C).lift_fst _ _ _

@[simp] theorem pair_snd (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ snd _ _ = g :=
  Hom.ext <| (prod_pb B C).lift_snd _ _ _

@[simp] theorem pair_fst_snd (A B : SFT S) : pair (fst A B) (snd A B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem comp_pair (f : A ⟶ B) (g : B ⟶ C) (h : B ⟶ D) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h) := by
  apply prod_ext <;> simp

def prodIsLimit (A B : SFT S) :
    IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ pair pair_fst pair_snd
    (fun _ _ _ h k => prod_ext (h.trans (pair_fst _ _).symm) (k.trans (pair_snd _ _).symm))

def prodMap (f : A ⟶ B) (g : C ⟶ D) : A.prod C ⟶ B.prod D :=
  pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[simp] theorem prodMap_fst (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ fst _ _ = fst _ _ ≫ f := pair_fst _ _

@[simp] theorem prodMap_snd (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ snd _ _ = snd _ _ ≫ g := pair_snd _ _

@[simp] theorem prodMap_id (A B : SFT S) : prodMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem prodMap_comp {F : SFT S} (f : A ⟶ B) (f' : B ⟶ C)
    (g : D ⟶ E) (g' : E ⟶ F) :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' := by
  apply prod_ext
  · rw [prodMap_fst, Category.assoc, prodMap_fst, ← Category.assoc (prodMap f g), prodMap_fst, Category.assoc]
  · rw [prodMap_snd, Category.assoc, prodMap_snd, ← Category.assoc (prodMap f g), prodMap_snd, Category.assoc]

def prodFunctor (S : Scheme.{u}) : SFT S × SFT S ⥤ SFT S where
  obj A := A.1.prod A.2
  map f := prodMap f.1 f.2
  map_id _ := prodMap_id _ _
  map_comp _ _ := prodMap_comp _ _ _ _

@[simp] lemma prodFunctor_obj (A : SFT S × SFT S) :
    (prodFunctor S).obj A = A.1.prod A.2 := rfl

@[simp] lemma prodFunctor_map {A B : SFT S × SFT S} (f : A ⟶ B) :
    (prodFunctor S).map f = prodMap f.1 f.2 := rfl

def prodIso (e : A ≅ B) (d : C ≅ D) : A.prod C ≅ B.prod D where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  hom_inv_id := by rw [← prodMap_comp, e.hom_inv_id, d.hom_inv_id, prodMap_id]
  inv_hom_id := by rw [← prodMap_comp, e.inv_hom_id, d.inv_hom_id, prodMap_id]

instance (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  (prodIso (asIso f) (asIso g)).isIso_hom

/-! ## Cartesian arrows -/

structure Cart (u : S ⟶ T) (A : SFT S) (B : SFT T) where
  hom : A.X ⟶ B.X
  pb : IsPullback hom A.π B.π u

lemma Cart.ext {u : S ⟶ T} {A : SFT S} {B : SFT T} {w v : Cart u A B} (h0 : @w.hom = @v.hom) : w = v := by
  cases w; cases v; cases h0; rfl

variable {A' B' C' : SFT T} {u : S ⟶ T}

namespace Cart

@[simp] lemma overBase (a : Cart u A A') :
    a.hom ≫ A'.π = A.π ≫ u := a.pb.w

/-- Two maps are compatible with base change. -/
def Comm (a : Cart u A A') (b : Cart u B B') (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  f.hom ≫ b.hom = a.hom ≫ g.hom

variable {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'}
  {f : A ⟶ B} {g : A' ⟶ B'}

lemma Comm.eq (h : a.Comm b f g) : f.hom ≫ b.hom = a.hom ≫ g.hom := h

lemma Comm.eq_assoc (h : a.Comm b f g) {W : Scheme} (l : B'.X ⟶ W) :
    f.hom ≫ b.hom ≫ l = a.hom ≫ g.hom ≫ l := by rw [← Category.assoc, h.eq, Category.assoc]

lemma comm_id (a : Cart u A A') : a.Comm a (𝟙 _) (𝟙 _) := by simp [Comm]

lemma Comm.comp {f' : B ⟶ C} {g' : B' ⟶ C'} (h : a.Comm b f g) (h' : b.Comm c f' g') :
    a.Comm c (f ≫ f') (g ≫ g') := by simp [Comm, h'.eq, h.eq_assoc]

lemma Comm.pb (h : a.Comm b f g) : IsPullback a.hom f.hom g.hom b.hom :=
  .of_bot (by simpa only [f.over, g.over] using a.pb) h.eq.symm b.pb

lemma hom_ext (b : Cart u B B') {f₁ f₂ : A ⟶ B}
    (h : f₁.hom ≫ b.hom = f₂.hom ≫ b.hom) : f₁ = f₂ :=
  Hom.ext <| b.pb.hom_ext h (f₁.over.trans f₂.over.symm)

lemma Comm.unique {f₁ : A ⟶ B} (h : a.Comm b f g) (k : a.Comm b f₁ g) : f = f₁ :=
  b.hom_ext (h.eq.trans k.eq.symm)

def liftMap (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') : A ⟶ B :=
  ⟨b.pb.lift (a.hom ≫ g.hom) A.π (by simp), b.pb.lift_snd _ _ _⟩

lemma comm_liftMap (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') :
    a.Comm b (a.liftMap b g) g :=
  b.pb.lift_fst _ _ _

@[simp] lemma liftMap_hom (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') :
    (a.liftMap b g).hom ≫ b.hom = a.hom ≫ g.hom :=
  (a.comm_liftMap b g).eq

lemma Comm.liftMap_eq (h : a.Comm b f g) : a.liftMap b g = f :=
  (a.comm_liftMap b g).unique h

@[simp] lemma liftMap_id (a : Cart u A A') :
    a.liftMap a (𝟙 _) = 𝟙 _ := a.comm_id.liftMap_eq

lemma liftMap_comp (a : Cart u A A') (b : Cart u B B') (c : Cart u C C')
    (g : A' ⟶ B') (h : B' ⟶ C') :
    a.liftMap b g ≫ b.liftMap c h = a.liftMap c (g ≫ h) :=
  ((a.comm_liftMap b g).comp (b.comm_liftMap c h)).liftMap_eq.symm

def liftIso (a : Cart u A A') (b : Cart u B B') (e : A' ≅ B') : A ≅ B where
  hom := a.liftMap b e.hom
  inv := b.liftMap a e.inv
  hom_inv_id := by rw [liftMap_comp, e.hom_inv_id, liftMap_id]
  inv_hom_id := by rw [liftMap_comp, e.inv_hom_id, liftMap_id]

instance (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') [IsIso g] :
    IsIso (a.liftMap b g) :=
  (a.liftIso b (asIso g)).isIso_hom

def iso (a : Cart u A A') (b : Cart u B A') : A ≅ B :=
  a.liftIso b (Iso.refl _)

lemma comm_iso (a : Cart u A A') (b : Cart u B A') :
    a.Comm b (a.iso b).hom (𝟙 _) := a.comm_liftMap b _

@[simp] lemma iso_hom (a : Cart u A A') (b : Cart u B A') :
    (a.iso b).hom.hom ≫ b.hom = a.hom := by rw [(a.comm_iso b).eq, id_hom, Category.comp_id]

@[simp] lemma iso_inv (a : Cart u A A') (b : Cart u B A') :
    (a.iso b).inv.hom ≫ a.hom = b.hom := b.iso_hom a

variable {v : T ⟶ U} {A'' B'' : SFT U}

def id (A : SFT S) : Cart (𝟙 S) A A := ⟨𝟙 _, .id_horiz _⟩

@[simp] lemma id_hom : (id A).hom = 𝟙 _ := rfl

def ofIso (e : A ≅ B) : Cart (𝟙 S) A B :=
  ⟨e.hom.hom, .of_horiz_isIso ⟨by rw [e.hom.over, Category.comp_id]⟩⟩

instance (a : Cart u A A') [IsIso u] : IsIso a.hom :=
  a.pb.isIso_fst_of_isIso

def comp (a : Cart u A A') (a' : Cart v A' A'') : Cart (u ≫ v) A A'' :=
  ⟨a.hom ≫ a'.hom, a.pb.paste_horiz a'.pb⟩

@[simp] lemma comp_hom (a : Cart u A A') (a' : Cart v A' A'') :
    (a.comp a').hom = a.hom ≫ a'.hom := rfl

lemma comm_refl (f : A ⟶ B) : (id A).Comm (id B) f f := by simp [Comm]

lemma Comm.trans {a' : Cart v A' A''} {b' : Cart v B' B''} {g' : A'' ⟶ B''}
    (h : a.Comm b f g) (k : a'.Comm b' g g') :
    (a.comp a').Comm (b.comp b') f g' := by simp [Comm, h.eq_assoc, k.eq]

def cast (a : Cart u A A') {u' : S ⟶ T} (e : u = u') : Cart u' A A' :=
  ⟨a.hom, e ▸ a.pb⟩

@[simp] lemma cast_hom (a : Cart u A A') {u' : S ⟶ T} (e : u = u') :
    (a.cast e).hom = a.hom := rfl

lemma Comm.cast (h : a.Comm b f g) {u' : S ⟶ T} (e : u = u') :
    (a.cast e).Comm (b.cast e) f g := h

end Cart

/-! ## Base change -/

def baseChange (A : SFT T) (u : S ⟶ T) : SFT S :=
  ⟨pullback A.π u, pullback.snd A.π u⟩

def cart (A : SFT T) (u : S ⟶ T) : Cart u (A.baseChange u) A :=
  ⟨pullback.fst A.π u, .of_hasPullback A.π u⟩

def Hom.baseChange (f : A' ⟶ B') (u : S ⟶ T) : A'.baseChange u ⟶ B'.baseChange u :=
  (A'.cart u).liftMap (B'.cart u) f

lemma comm_baseChange (f : A' ⟶ B') (u : S ⟶ T) :
    (A'.cart u).Comm (B'.cart u) (f.baseChange u) f :=
  (A'.cart u).comm_liftMap (B'.cart u) f

@[simp] lemma baseChange_cart (f : A' ⟶ B') (u : S ⟶ T) :
    (f.baseChange u).hom ≫ (B'.cart u).hom = (A'.cart u).hom ≫ f.hom :=
  (comm_baseChange f u).eq

@[simp] lemma baseChange_id :
    Hom.baseChange (𝟙 A') u = 𝟙 _ :=
  (A'.cart u).liftMap_id

@[simp] lemma baseChange_comp (f : A' ⟶ B') (g : B' ⟶ C') (u : S ⟶ T) :
    (f ≫ g).baseChange u = f.baseChange u ≫ g.baseChange u :=
  ((A'.cart u).liftMap_comp (B'.cart u) (C'.cart u) f g).symm

def baseChangeFunctor (u : S ⟶ T) : SFT T ⥤ SFT S where
  obj A := A.baseChange u
  map f := f.baseChange u
  map_id _ := baseChange_id
  map_comp _ _ := baseChange_comp _ _ u

instance (f : A' ⟶ B') (u : S ⟶ T) [IsIso f] : IsIso (f.baseChange u) :=
  inferInstanceAs (IsIso ((baseChangeFunctor u).map f))

/-! ## Postcomposition -/

abbrev post (A : SFT S) (u : S ⟶ T) [IsSFT u] : SFT T :=
  ⟨A.X, A.π ≫ u⟩

def Hom.post (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] : A.post u ⟶ B.post u :=
  ⟨f.hom, by rw [← Category.assoc, f.over]⟩

@[simp] lemma post_X (u : S ⟶ T) [IsSFT u] : (A.post u).X = A.X := rfl
@[simp] lemma post_π (u : S ⟶ T) [IsSFT u] : (A.post u).π = A.π ≫ u := rfl
@[simp] lemma post_hom (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] :
    (f.post u).hom = f.hom := rfl

@[simp] lemma post_id (u : S ⟶ T) [IsSFT u] : Hom.post (𝟙 A) u = 𝟙 _ := rfl
@[simp] lemma post_comp (f : A ⟶ B) (g : B ⟶ C) (u : S ⟶ T) [IsSFT u] :
    (f ≫ g).post u = f.post u ≫ g.post u := rfl

def postFunctor (u : S ⟶ T) [IsSFT u] : SFT S ⥤ SFT T where
  obj A := A.post u
  map f := f.post u
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] [IsIso f] : IsIso (f.post u) :=
  inferInstanceAs (IsIso ((postFunctor u).map f))

/-! ## Products and base change -/

namespace Cart

def base (u : S ⟶ T) : Cart u (SFT.base S) (SFT.base T) :=
  ⟨u, .id_vert u⟩

@[simp] lemma base_hom : (base u).hom = u := rfl

lemma comm_toBase (a : Cart u A A') : a.Comm (base u) A.toBase A'.toBase :=
  a.overBase.symm

variable (a : Cart u A A') (b : Cart u B B')

def prodHom : (A.prod B).X ⟶ (A'.prod B').X :=
  (prod_pb A' B').lift ((fst A B).hom ≫ a.hom) ((snd A B).hom ≫ b.hom) (by simp; rw [← Category.assoc, ← Category.assoc, (fst A B).over, (snd A B).over])

lemma prodHom_fst :
    a.prodHom b ≫ (fst _ _).hom = (fst _ _).hom ≫ a.hom :=
  (prod_pb A' B').lift_fst _ _ _

lemma prodHom_snd :
    a.prodHom b ≫ (snd _ _).hom = (snd _ _).hom ≫ b.hom :=
  (prod_pb A' B').lift_snd _ _ _

lemma prodHom_pb_fst :
    IsPullback (a.prodHom b) (fst _ _).hom (fst _ _).hom a.hom := by
  refine IsPullback.of_right ?_ (a.prodHom_fst b) (prod_pb A' B').flip
  rw [prodHom_snd, a.overBase]
  exact (prod_pb A B).flip.paste_horiz b.pb

def prod : Cart u (A.prod B) (A'.prod B') where
  hom := a.prodHom b
  pb := by
    rw [← (fst A B).over, ← (fst A' B').over]
    exact (a.prodHom_pb_fst b).paste_vert a.pb

lemma comm_fst : (a.prod b).Comm a (fst _ _) (fst _ _) := (a.prodHom_fst b).symm
lemma comm_snd : (a.prod b).Comm b (snd _ _) (snd _ _) := (a.prodHom_snd b).symm

@[simp] lemma prod_fst :
    (a.prod b).hom ≫ (fst _ _).hom = (fst _ _).hom ≫ a.hom := a.prodHom_fst b

@[simp] lemma prod_snd :
    (a.prod b).hom ≫ (snd _ _).hom = (snd _ _).hom ≫ b.hom := a.prodHom_snd b

end Cart

@[simp] lemma pair_fst_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (fst _ _).hom = f.hom := by rw [← comp_hom, pair_fst]

@[simp] lemma pair_snd_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (snd _ _).hom = g.hom := by rw [← comp_hom, pair_snd]

@[simp] lemma prodMap_fst_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (fst _ _).hom = (fst _ _).hom ≫ f.hom := by
  rw [← comp_hom, prodMap_fst, comp_hom]

@[simp] lemma prodMap_snd_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (snd _ _).hom = (snd _ _).hom ≫ g.hom := by
  rw [← comp_hom, prodMap_snd, comp_hom]

variable {D' : SFT T} {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'} {d : Cart u D D'}

lemma Cart.Comm.pair {f : A ⟶ B} {f' : A' ⟶ B'} {g : A ⟶ C} {g' : A' ⟶ C'}
    (h : a.Comm b f f') (k : a.Comm c g g') :
    a.Comm (b.prod c) (pair f g) (pair f' g') := by
  apply (prod_pb B' C').hom_ext
  · simp [h.eq]; rw [← Category.assoc, pair_fst_hom, h.eq]
  · simp [k.eq]; rw [← Category.assoc, pair_snd_hom, k.eq]

lemma Cart.Comm.prodMap {f : A ⟶ B} {f' : A' ⟶ B'} {g : C ⟶ D} {g' : C' ⟶ D'}
    (h : a.Comm b f f') (k : c.Comm d g g') :
    (a.prod c).Comm (b.prod d) (prodMap f g) (prodMap f' g') :=
  ((a.comm_fst c).comp h).pair ((a.comm_snd c).comp k)

/-! ## Coherence isomorphisms -/

lemma Cart.comm_iso_inv (a : Cart u A A') (b : Cart u B A') :
    b.Comm a (a.iso b).inv (𝟙 _) := b.comm_iso a

namespace Cart

lemma Comm.iso_natural {c : Cart u C A'} {d : Cart u D B'}
    {f : A ⟶ B} {g : C ⟶ D} {f' : A' ⟶ B'}
    (h : a.Comm b f f') (k : c.Comm d g f') :
    f ≫ (b.iso d).hom = (a.iso c).hom ≫ g := by
  apply d.hom_ext
  simp [h.eq, k.eq]; rw [← Category.assoc, iso_hom]

lemma Comm.inv {f : A ≅ B} {f' : A' ≅ B'} (h : a.Comm b f.hom f'.hom) :
    b.Comm a f.inv f'.inv := by
  unfold Comm
  calc
    _ = f.inv.hom ≫ a.hom ≫ f'.hom.hom ≫ f'.inv.hom := by rw [hom_inv_hom, Category.comp_id]
    _ = _ := by rw [← h.eq_assoc, ← Category.assoc, inv_hom_hom, Category.id_comp]

end Cart

def baseChangeBaseIso (u : S ⟶ T) : (base T).baseChange u ≅ base S :=
  ((base T).cart u).iso (Cart.base u)

def baseChangeProdIso (A B : SFT T) (u : S ⟶ T) :
    (A.prod B).baseChange u ≅ (A.baseChange u).prod (B.baseChange u) :=
  ((A.prod B).cart u).iso ((A.cart u).prod (B.cart u))

@[simp] lemma baseChangeProdIso_hom_fst (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).hom ≫ fst _ _ = (fst A B).baseChange u := by
  have h := (((A.prod B).cart u).comm_iso _).comp ((A.cart u).comm_fst (B.cart u))
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[simp] lemma baseChangeProdIso_hom_snd (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).hom ≫ snd _ _ = (snd A B).baseChange u := by
  have h := (((A.prod B).cart u).comm_iso _).comp ((A.cart u).comm_snd (B.cart u))
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[simp] lemma baseChangeProdIso_inv_fst (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).inv ≫ (fst A B).baseChange u = fst _ _ := by
  rw [← baseChangeProdIso_hom_fst, Iso.inv_hom_id_assoc]

@[simp] lemma baseChangeProdIso_inv_snd (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).inv ≫ (snd A B).baseChange u = snd _ _ := by
  rw [← baseChangeProdIso_hom_snd, Iso.inv_hom_id_assoc]

lemma baseChangeProdIso_naturality (f : A' ⟶ B') (g : C' ⟶ D') (u : S ⟶ T) :
    (prodMap f g).baseChange u ≫ (baseChangeProdIso _ _ _).hom =
    (baseChangeProdIso _ _ _).hom ≫ prodMap (f.baseChange u) (g.baseChange u) :=
  (comm_baseChange _ _).iso_natural ((comm_baseChange _ _).prodMap (comm_baseChange _ _))

def baseChangeIdIso (A : SFT S) : A.baseChange (𝟙 S) ≅ A :=
  (A.cart (𝟙 S)).iso (Cart.id A)

lemma baseChangeIdIso_naturality (f : A ⟶ B) :
    f.baseChange (𝟙 S) ≫ B.baseChangeIdIso.hom = A.baseChangeIdIso.hom ≫ f :=
  (comm_baseChange f _).iso_natural (Cart.comm_refl f)

@[simp] lemma baseChangeIdIso_hom (A : SFT S) :
    A.baseChangeIdIso.hom.hom = (A.cart (𝟙 S)).hom := by
  simpa [baseChangeIdIso] using (A.cart (𝟙 S)).iso_hom (Cart.id A)

def baseChangeCompIso (A : SFT U) (u : S ⟶ T) (v : T ⟶ U)
    (w : S ⟶ U) (e : u ≫ v = w) :
    (A.baseChange v).baseChange u ≅ A.baseChange w :=
  ((((A.baseChange v).cart u).comp (A.cart v)).cast e).iso (A.cart w)

variable {G H : SFT U} (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U)

lemma baseChangeCompIso_naturality (e : u ≫ v = w) (f : G ⟶ H) :
    (f.baseChange v).baseChange u ≫ (H.baseChangeCompIso u v w e).hom =
    (G.baseChangeCompIso u v w e).hom ≫ f.baseChange w :=
  (((comm_baseChange _ u).trans (comm_baseChange f v)).cast e).iso_natural
    (comm_baseChange f w)

@[simp] lemma baseChangeCompIso_hom (e : u ≫ v = w) :
    (G.baseChangeCompIso u v w e).hom.hom ≫ (G.cart w).hom =
    ((G.baseChange v).cart u).hom ≫ (G.cart v).hom :=
  Cart.iso_hom _ _

@[simp] lemma baseChangeCompIso_inv (e : u ≫ v = w) :
    (G.baseChangeCompIso u v w e).inv.hom ≫ ((G.baseChange v).cart u).hom ≫ (G.cart v).hom =
    (G.cart w).hom :=
  Cart.iso_inv _ _

end AlgebraicGeometry.SFT

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Point.Aff
section

/-! # Affine SFT schemes -/

section
noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SFT

variable (R A B C : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C] [Algebra.FiniteType R A] [Algebra.FiniteType R B]
  [Algebra.FiniteType R C]

/-- Affine SFT scheme of a finite type algebra. -/
abbrev aff : SchFT R where
  X := Sp A
  π := Sp.map (algebraMap R A)
  sft := {
    toIsSeparated := by infer_instance
    toQuasiCompact := by infer_instance
    toLocallyOfFiniteType := by
      rw [Sp.map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
  }

variable {R A B C}

def affMap (f : A →ₐ[R] B) : aff R B ⟶ aff R A :=
  ⟨Sp.map f.toRingHom, by
    change Sp.map _ ≫ Sp.map _ = Sp.map _
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext f.commutes)⟩

lemma affMap_hom (f : A →ₐ[R] B) : (affMap f).hom = Sp.map f.toRingHom := rfl

@[simp] lemma affMap_id : affMap (AlgHom.id R A) = 𝟙 _ :=
  Hom.ext Sp.map_id

lemma affMap_comp (g : B →ₐ[R] C) (f : A →ₐ[R] B) :
    affMap (g.comp f) = affMap g ≫ affMap f :=
  Hom.ext (Sp.map_comp g.toRingHom f.toRingHom)

def affPre (f : aff R B ⟶ aff R A) : A →ₐ[R] B where
  toRingHom := Sp.pre f.hom
  commutes' r := by
    have : (Sp.pre f.hom).comp (algebraMap R A) = algebraMap R B := by
      rw [← Sp.pre_map ((Sp.pre _).comp _), Sp.map_comp, Sp.map_pre]
      change Sp.pre (f.hom ≫ (aff R A).π) = _
      rw [f.over]
      exact Sp.pre_map _
    exact DFunLike.congr_fun this r

@[simp] lemma affMap_pre (f : aff R B ⟶ aff R A) : affMap (affPre f) = f :=
  Hom.ext (Sp.map_pre _)

@[simp] lemma affPre_map (f : A →ₐ[R] B) : affPre (affMap f) = f :=
  AlgHom.coe_ringHom_injective (Sp.pre_map _)

def affHomEquiv : (A →ₐ[R] B) ≃ (aff R B ⟶ aff R A) :=
  ⟨affMap, affPre, affPre_map, affMap_pre⟩

lemma affMap_injective : Function.Injective (affMap : (A →ₐ[R] B) → _) :=
  affHomEquiv.injective

def affIso (e : A ≃ₐ[R] B) : aff R B ≅ aff R A where
  hom := affMap e.toAlgHom
  inv := affMap e.symm.toAlgHom
  hom_inv_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.apply_symm_apply)
  inv_hom_id := by
    rw [← affMap_comp, ← affMap_id]
    exact congrArg affMap (AlgHom.ext e.symm_apply_apply)

/-- Affine SFT schemes come from finite-type algebras. -/
lemma exists_aff (X : SchFT R) [IsAffine X.X] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A),
      Nonempty (X ≅ aff R A) := by
  let e := X.X.isoSpec
  let f := Sp.pre (e.inv ≫ X.π)
  have hf : Sp.map f = _ := Sp.map_pre (e.inv ≫ X.π)
  have : LocallyOfFiniteType (Sp.map f) := by rw [hf]; infer_instance
  rw [Sp.map, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at this
  refine ⟨_, _, f.toAlgebra, this, ⟨isoMk e ?_⟩⟩
  change e.hom ≫ Sp.map f = _
  rw [hf, e.hom_inv_id_assoc]

open scoped TensorProduct

lemma tensorSquare (R S T : Type u)
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    IsPullback (Sp.map (algebraMap S (S ⊗[R] T)))
      (Sp.map Algebra.TensorProduct.includeRight.toRingHom)
      (Sp.map (algebraMap R S)) (Sp.map (algebraMap R T)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R S T)

/-- Tensor product as base change. -/
def affCart (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Algebra.FiniteType R A] :
    Cart (Sp.map (algebraMap R S)) (aff S (S ⊗[R] A)) (aff R A) :=
  ⟨Sp.map Algebra.TensorProduct.includeRight.toRingHom, (tensorSquare _ _ _).flip⟩

variable (S : Type u) [CommRing S] [Algebra R S]

lemma affCart_hom :
    (affCart R S A).hom = Sp.map Algebra.TensorProduct.includeRight.toRingHom := rfl

lemma affCart_comm (f : A →ₐ[R] B) :
    (affCart R S B).Comm (affCart R S A)
      (affMap (Algebra.TensorProduct.map (AlgHom.id S S) f)) (affMap f) := by
  rw [Cart.Comm, affMap_hom, affMap_hom, affCart_hom, affCart_hom, ← Sp.map_comp, ← Sp.map_comp]
  refine congrArg Sp.map (RingHom.ext fun x => ?_)
  exact Algebra.TensorProduct.map_tmul ..

end AlgebraicGeometry.SFT

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Point.Yoneda
section

/-! # Working via points

Yoneda for affine tests (`Scheme.Hom.ofPt`) and accompanying API, including
pullbacks and detection of mono/iso, and relative versions (`SFT.Hom.ofPt`).
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u
variable {X Y Z S P : Scheme.{u}}
variable {R T : Type u} [CommRing R] [CommRing T]

namespace Scheme

lemma pt.ext_local {x y : X.pt R}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (f : R →+* A), x.map f = y.map f) :
    x = y := by
  apply pt.ext
  apply Hom.ext_local_pt
  intro A _ _ z
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact h f

lemma OpenCover.exists_pt (𝒰 : X.OpenCover) [IsLocalRing R] (x : X.pt R) :
    ∃ i y, (𝒰.f i).pt y = x :=
  ⟨_, _, x.pt_lift _ (𝒰.covers x.support)⟩

lemma exists_localPt_of_cover (F : ∀ {A : Type u} [CommRing A] [IsLocalRing A], X.pt A → Y.pt A)
    (𝒰 : OpenCover.{v} X)
    (h : ∀ i, ∃ f : 𝒰.X i ⟶ Y, ∀ {A : Type u} [CommRing A] [IsLocalRing A]
      (x : (𝒰.X i).pt A), f.pt x = F ((𝒰.f i).pt x)) :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] [IsLocalRing A] (x : X.pt A), f.pt x = F x := by
  choose g hg using h
  have key (i j : 𝒰.I₀) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    apply Hom.ext_local_pt
    intro A _ _ x
    rw [pt.pt_comp, pt.pt_comp, hg, hg, ← pt.pt_comp, ← pt.pt_comp, pullback.condition]
  refine ⟨𝒰.glueMorphisms g key, ?_⟩
  intro A _ _ x
  obtain ⟨i, y, rfl⟩ := OpenCover.exists_pt 𝒰 x
  rw [← pt.pt_comp, 𝒰.ι_glueMorphisms]
  exact hg i y

section yoneda

variable (F : ∀ {A : Type u} [CommRing A], X.pt A → Y.pt A)
  (h : ∀ {A B : Type u} [CommRing A] [CommRing B] (x : X.pt A) (f : A →+* B),
    F (x.map f) = (F x).map f)
include h

private lemma exists_pt_affine (p : Sp R ⟶ X) :
    ∃ f : Sp R ⟶ Y, ∀ {A : Type u} [CommRing A] (x : (Sp R).pt A),
      f.pt x = F (p.pt x) := by
  refine ⟨(F ⟨p⟩).hom, ?_⟩
  intro A _ x
  obtain ⟨g, rfl⟩ := Sp.ptEquiv.symm.surjective x
  exact (h ⟨p⟩ g).symm

lemma exists_hom_of_pt :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] (x : X.pt A), f.pt x = F x := by
  obtain ⟨f, hf⟩ := exists_localPt_of_cover (fun x => F x) X.affineCover (by
    intro i
    obtain ⟨f, hf⟩ := exists_pt_affine F h (X.affineCover.f i)
    exact ⟨f, fun x => hf x⟩)
  refine ⟨f, ?_⟩
  intro A _ x
  apply pt.ext_local
  intro B _ _ g
  rw [← h, ← pt.pt_map]
  exact hf _

/-- Construct a scheme morphism from a natural operation on affine points. -/
def Hom.ofPt : X ⟶ Y := (exists_hom_of_pt F h).choose

@[simp] lemma Hom.ofPt_pt (x : X.pt R) : (Hom.ofPt F h).pt x = F x :=
  (exists_hom_of_pt F h).choose_spec x

end yoneda

namespace Hom

lemma mono_of_localPt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A], Function.Injective (f.pt : X.pt A → _)) :
    Mono f := by
  constructor
  intro Z g k eq
  apply ext_local_pt
  intro A _ _ z
  apply h
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, eq]

lemma mono_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A], Function.Injective (f.pt : X.pt A → _)) : Mono f :=
  f.mono_of_localPt (fun e => h e)

lemma pt_bijective (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (f.pt : X.pt R → _) := by
  refine ⟨f.pt_injective, fun y => ⟨(inv f).pt y, ?_⟩⟩
  rw [← Scheme.pt.pt_comp, IsIso.inv_hom_id, Scheme.pt.pt_id]

/-- Lift a map through a mono if every affine point lies in its range. -/
lemma lifts_of_pt (f : X ⟶ Y) [Mono f] (g : Z ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (z : Z.pt A), g.pt z ∈ Set.range f.pt) :
    ∃ l : Z ⟶ X, l ≫ f = g := by
  choose l hl using @h

  obtain ⟨k, hk⟩ := exists_hom_of_pt l (by
    intro A B _ _ z t
    apply f.pt_injective
    simp only [hl, Scheme.pt.pt_map])
  refine ⟨k, ext_pt _ _ ?_⟩
  intro A _ z
  rw [Scheme.pt.pt_comp, hk, hl]

lemma isIso_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A], Function.Bijective (f.pt : X.pt A → _)) :
    IsIso f := by
  have := f.mono_of_pt (fun e => h.injective e)
  obtain ⟨g, hg⟩ := f.lifts_of_pt (𝟙 _) (fun _ => h.surjective _)
  exact ⟨⟨g, (cancel_mono f).mp (by rw [Category.assoc, hg, Category.comp_id,
    Category.id_comp]), hg⟩⟩

end Hom

end Scheme

end AlgebraicGeometry

open AlgebraicGeometry

namespace CategoryTheory.IsPullback

universe u
variable {P X Y S : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
variable {R : Type u} [CommRing R]

lemma pt_comm (h : IsPullback p q f g) (x : P.pt R) :
    f.pt (p.pt x) = g.pt (q.pt x) := by
  rw [← Scheme.pt.pt_comp, h.w, Scheme.pt.pt_comp]

lemma pt_ext (h : IsPullback p q f g) {x y : P.pt R}
    (hp : p.pt x = p.pt y) (hq : q.pt x = q.pt y) : x = y :=
  Scheme.pt.ext (h.hom_ext (congrArg Scheme.pt.hom hp) (congrArg Scheme.pt.hom hq))

def ptLift (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : P.pt R :=
  ⟨h.lift x.hom y.hom (congrArg Scheme.pt.hom e)⟩

@[simp] lemma ptLift_fst (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : p.pt (h.ptLift x y e) = x :=
  Scheme.pt.ext (h.lift_fst ..)

@[simp] lemma ptLift_snd (h : IsPullback p q f g) (x : X.pt R) (y : Y.pt R)
    (e : f.pt x = g.pt y) : q.pt (h.ptLift x y e) = y :=
  Scheme.pt.ext (h.lift_snd ..)

lemma lift_pt_bijective {P' : Scheme.{u}} {p' : P' ⟶ X} {q' : P' ⟶ Y}
    (h : IsPullback p q f g) (w : p' ≫ f = q' ≫ g)
    (inj : ∀ {z z' : P'.pt R}, p'.pt z = p'.pt z' → q'.pt z = q'.pt z' → z = z')
    (surj : ∀ (x : X.pt R) (y : Y.pt R), f.pt x = g.pt y →
      ∃ z, p'.pt z = x ∧ q'.pt z = y) :
    Function.Bijective ((h.lift p' q' w).pt : P'.pt R → _) := by
  have hp (z : P'.pt R) : p.pt ((h.lift p' q' w).pt z) = p'.pt z := by
    rw [← Scheme.pt.pt_comp, h.lift_fst]
  have hq (z : P'.pt R) : q.pt ((h.lift p' q' w).pt z) = q'.pt z := by
    rw [← Scheme.pt.pt_comp, h.lift_snd]
  constructor
  · intro z z' e
    exact inj (by rw [← hp, ← hp, e]) (by rw [← hq, ← hq, e])
  · intro z
    obtain ⟨t, ht, ht'⟩ := surj _ _ (h.pt_comm z)
    exact ⟨t, h.pt_ext ((hp t).trans ht) ((hq t).trans ht')⟩

lemma of_pt (w : p ≫ f = q ≫ g)
    (inj : ∀ {R : Type u} [CommRing R] {z z' : P.pt R},
      p.pt z = p.pt z' → q.pt z = q.pt z' → z = z')
    (surj : ∀ {R : Type u} [CommRing R] (x : X.pt R) (y : Y.pt R),
      f.pt x = g.pt y → ∃ z, p.pt z = x ∧ q.pt z = y) :
    IsPullback p q f g := by
  have h := of_hasPullback f g
  have : IsIso (h.lift p q w) := Scheme.Hom.isIso_of_pt _ (by
    intro R _
    exact h.lift_pt_bijective w inj surj)
  exact of_iso_pullback ⟨w⟩ (asIso (h.lift p q w)) (h.lift_fst ..) (h.lift_snd ..)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry.SFT

universe u
variable {S T : Scheme.{u}} {X Y Z W : SFT S}
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
variable {s : S.pt A}

lemma Hom.ext_local_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A]
      {s : S.pt A} (x : X.pt s), f.pt x = g.pt x) : f = g :=
  Hom.ext (Scheme.Hom.ext_local_pt _ _ (fun x => congrArg Subtype.val (h ⟨x, rfl⟩)))

lemma Hom.ext_pt (f g : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] {s : S.pt A} (x : X.pt s), f.pt x = g.pt x) :
    f = g :=
  f.ext_local_pt g h

/-- Map on relative points along a ring map. -/
def pt.map (x : X.pt s) (f : A →+* B) : X.pt (s.map f) :=
  ⟨x.val.map f, by rw [Scheme.pt.pt_map, x.property]⟩

@[simp] lemma pt.map_val (x : X.pt s) (f : A →+* B) :
    (x.map f).val = x.val.map f := rfl

/-- Transport to specified equal fiber. -/
def pt.cast (x : X.pt s) {t : S.pt A} (e : s = t) : X.pt t := ⟨x.val, x.property.trans e⟩

@[simp] lemma pt.cast_val (x : X.pt s) {t : S.pt A} (e : s = t) : (x.cast e).val = x.val := rfl

lemma pt.cast_rfl (x : X.pt s) : x.cast rfl = x := rfl

lemma pt.map_id (x : X.pt s) :
    (x.map (RingHom.id A)).cast s.map_id = x :=
  Subtype.ext x.val.map_id

lemma pt.map_map (x : X.pt s) (f : A →+* B) (g : B →+* C) :
    ((x.map f).map g).cast (s.map_map f g) = x.map (g.comp f) :=
  Subtype.ext (x.val.map_map f g)

@[simp] lemma Hom.pt_map (f : X ⟶ Y) (x : X.pt s) (g : A →+* B) :
    f.pt (x.map g) = (f.pt x).map g :=
  Subtype.ext (Scheme.pt.pt_map ..)

lemma Hom.pt_cast (f : X ⟶ Y) (x : X.pt s) {t : S.pt A} (e : s = t) :
    f.pt (x.cast e) = (f.pt x).cast e := rfl

lemma fiberwise_congr (F : ∀ {s : S.pt A}, X.pt s → Y.pt s)
    {t : S.pt A} {x : X.pt s} {y : X.pt t} (e : x.val = y.val) :
    (F x).val = (F y).val := by
  obtain rfl : s = t := x.property.symm.trans ((congrArg _ e).trans y.property)
  rw [Subtype.ext e]

section yoneda

variable (F : ∀ {A : Type u} [CommRing A] {s : S.pt A}, X.pt s → Y.pt s)
  (h : ∀ {A B : Type u} [CommRing A] [CommRing B] {s : S.pt A}
      (x : X.pt s) (f : A →+* B), F (x.map f) = (F x).map f)
include h

lemma exists_hom_of_pt :
    ∃ f : X ⟶ Y, ∀ {A : Type u} [CommRing A] {s : S.pt A} (x : X.pt s),
      f.pt x = F x := by
  obtain ⟨f, hf⟩ := Scheme.exists_hom_of_pt (fun x => (F ⟨x, rfl⟩).val) (by
    intro A B _ _ x g
    exact (fiberwise_congr F rfl).trans
      (congrArg Subtype.val (h ⟨x, rfl⟩ g)))
  have e : f ≫ Y.π = X.π := by
    apply Scheme.Hom.ext_pt
    intro A _ x
    rw [Scheme.pt.pt_comp, hf]
    exact (F _).property
  exact ⟨⟨f, e⟩, fun x =>
    Subtype.ext ((hf x.val).trans (fiberwise_congr F rfl))⟩

def Hom.ofPt : X ⟶ Y := (exists_hom_of_pt F h).choose

@[simp] lemma Hom.ofPt_pt (x : X.pt s) : (Hom.ofPt F h).pt x = F x :=
  (exists_hom_of_pt F h).choose_spec x

end yoneda

lemma Hom.pt_bijective (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (f.pt : X.pt s → _) := by
  have e (x : X.pt s) : (inv f).pt (f.pt x) = x := by
    rw [← pt_comp, IsIso.hom_inv_id, pt_id]
  refine ⟨Function.LeftInverse.injective e, fun y => ⟨(inv f).pt y, ?_⟩⟩
  rw [← pt_comp, IsIso.inv_hom_id, pt_id]

lemma Hom.injective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Injective (f.pt : X.pt s → _)) :
    Function.Injective (f.hom.pt : X.X.pt A → _) := by
  intro x y e
  have hy : X.π.pt y = X.π.pt x := by rw [← f.pt_over, ← f.pt_over, e]
  exact congrArg Subtype.val
    (h _ (a₁ := ⟨x, rfl⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext e))

lemma Hom.surjective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Surjective (f.pt : X.pt s → _)) :
    Function.Surjective (f.hom.pt : X.X.pt A → _) := by
  intro y
  obtain ⟨x, hx⟩ := h _ ⟨y, rfl⟩
  exact ⟨_, congrArg Subtype.val hx⟩

lemma Hom.bijective_pt_of_fiberwise (f : X ⟶ Y)
    (h : ∀ s : S.pt A, Function.Bijective (f.pt : X.pt s → _)) :
    Function.Bijective (f.hom.pt : X.X.pt A → _) :=
  ⟨f.injective_pt_of_fiberwise (fun s => (h s).injective),
    f.surjective_pt_of_fiberwise (fun s => (h s).surjective)⟩

lemma Hom.isIso_of_pt (f : X ⟶ Y)
    (h : ∀ {A : Type u} [CommRing A] (s : S.pt A), Function.Bijective (f.pt : X.pt s → _)) :
    IsIso f :=
  have := f.hom.isIso_of_pt (by intro _ _; exact f.bijective_pt_of_fiberwise h)
  isIso_of_hom f

def basePt (s : S.pt A) : (base S).pt s := ⟨s, Scheme.pt.pt_id _⟩

lemma basePt_unique (x : (base S).pt s) : x = basePt s :=
  Subtype.ext ((Scheme.pt.pt_id _).symm.trans x.property)

instance : Subsingleton ((base S).pt s) :=
  ⟨fun x y => (basePt_unique x).trans (basePt_unique y).symm⟩

def pairPt (x : X.pt s) (y : Y.pt s) : (X.prod Y).pt s :=
  ⟨(prod_pb X Y).ptLift x.val y.val (x.property.trans y.property.symm), by
    rw [← (fst _ _).pt_over, (prod_pb X Y).ptLift_fst]
    exact x.property⟩

@[simp] lemma fst_pairPt (x : X.pt s) (y : Y.pt s) :
    (fst _ _).pt (pairPt x y) = x :=
  Subtype.ext ((prod_pb X Y).ptLift_fst _ _ (x.property.trans y.property.symm))

@[simp] lemma snd_pairPt (x : X.pt s) (y : Y.pt s) :
    (snd _ _).pt (pairPt x y) = y :=
  Subtype.ext ((prod_pb X Y).ptLift_snd _ _ (x.property.trans y.property.symm))

lemma prod_pt_ext {x y : (X.prod Y).pt s} (h : (fst _ _).pt x = (fst _ _).pt y)
    (k : (snd _ _).pt x = (snd _ _).pt y) : x = y :=
  Subtype.ext ((prod_pb X Y).pt_ext (congrArg Subtype.val h) (congrArg Subtype.val k))

@[simp] lemma pairPt_fst_snd (x : (X.prod Y).pt s) :
    pairPt ((fst _ _).pt x) ((snd _ _).pt x) = x :=
  prod_pt_ext (fst_pairPt ..) (snd_pairPt ..)

@[simp] lemma pair_pt (f : X ⟶ Y) (g : X ⟶ Z) (x : X.pt s) :
    (pair f g).pt x = pairPt (f.pt x) (g.pt x) := by
  apply prod_pt_ext
  · rw [fst_pairPt, ← pt_comp, pair_fst]
  · rw [snd_pairPt, ← pt_comp, pair_snd]

@[simp] lemma prodMap_pt (f : X ⟶ Y) (g : Z ⟶ W) (x : (X.prod Z).pt s) :
    (prodMap f g).pt x = pairPt (f.pt ((fst _ _).pt x)) (g.pt ((snd _ _).pt x)) := by
  simp [prodMap]

lemma map_pairPt (x : X.pt s) (y : Y.pt s) (f : A →+* B) :
    (pairPt x y).map f = pairPt (x.map f) (y.map f) := by
  apply prod_pt_ext <;> simp

def prodPtEquiv (X Y : SFT S) (s : S.pt A) :
    (X.prod Y).pt s ≃ X.pt s × Y.pt s where
  toFun x := ((fst _ _).pt x, (snd _ _).pt x)
  invFun p := pairPt p.1 p.2
  left_inv := pairPt_fst_snd
  right_inv _ := Prod.ext (fst_pairPt ..) (snd_pairPt ..)

namespace Cart

variable {u : S ⟶ T} {X' Y' : SFT T}

def pt (a : Cart u X X') (x : X.pt s) : X'.pt (u.pt s) :=
  ⟨a.hom.pt x.val, by rw [a.pb.pt_comm, x.property]⟩

lemma pt_val (a : Cart u X X') (x : X.pt s) : (a.pt x).val = a.hom.pt x.val := rfl

lemma pt_bijective (a : Cart u X X') : Function.Bijective (a.pt : X.pt s → _) := by
  constructor
  · intro x y h
    exact Subtype.ext (a.pb.pt_ext (congrArg Subtype.val h)
      (x.property.trans y.property.symm))
  · intro y
    exact ⟨⟨a.pb.ptLift y.val s y.property, a.pb.ptLift_snd ..⟩,
      Subtype.ext (a.pb.ptLift_fst _ _ y.property)⟩

def ptEquiv (a : Cart u X X') (s : S.pt A) : X.pt s ≃ X'.pt (u.pt s) :=
  Equiv.ofBijective _ a.pt_bijective

def ptEquiv' (a : Cart u X X') {t : T.pt A} (h : u.pt s = t) : X.pt s ≃ X'.pt t :=
  Equiv.ofBijective (fun x => (a.pt x).cast h) (by subst t; exact a.pt_bijective)

lemma Comm.pt {a : Cart u X X'} {b : Cart u Y Y'}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : a.Comm b f g) (x : X.pt s) :
    b.pt (f.pt x) = g.pt (a.pt x) :=
  Subtype.ext (h.pb.pt_comm x.val).symm

lemma pt_map (a : Cart u X X') (x : X.pt s) (g : A →+* B) :
    a.pt (x.map g) = ((a.pt x).map g).cast (Scheme.pt.pt_map u s g).symm :=
  Subtype.ext (Scheme.pt.pt_map ..)

@[simp] lemma prod_pt (a : Cart u X X') (b : Cart u Y Y') (x : (X.prod Y).pt s) :
    (a.prod b).pt x = pairPt (a.pt ((fst _ _).pt x)) (b.pt ((snd _ _).pt x)) := by
  rw [(a.comm_fst b).pt, (a.comm_snd b).pt, pairPt_fst_snd]

lemma comp_pt {U : Scheme.{u}} {v : T ⟶ U} {Z : SFT U}
    (a : Cart u X X') (b : Cart v X' Z) (x : X.pt s) :
    (a.comp b).pt x = (b.pt (a.pt x)).cast (Scheme.pt.pt_comp ..).symm :=
  Subtype.ext (Scheme.pt.pt_comp ..)

end Cart

lemma baseChange_pt {X Y : SFT T} (f : X ⟶ Y) (u : S ⟶ T)
    (x : (X.baseChange u).pt s) :
    (Y.cart u).pt ((f.baseChange u).pt x) = f.pt ((X.cart u).pt x) :=
  (comm_baseChange f u).pt x

end AlgebraicGeometry.SFT

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.SolAff
section

/-! # Points of affine SFT schemes -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Sol

section
universe u
variable {R A B C D : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra R A] [Algebra R B] [Algebra.FiniteType R A] [Algebra.FiniteType R B] {ι : R →+* C}

/-- Solution as a relative SFT point. -/
def affPt (x : Sol ι A) : (aff R A).pt (Sp.pt ι) :=
  ptEquiv ι A x

lemma affPt_val (x : Sol ι A) : x.affPt.val = x.pt := rfl

lemma affPt_bijective : Function.Bijective (affPt : Sol ι A → _) :=
  (ptEquiv ι A).bijective

lemma affPt_map (x : Sol ι A) (σ : C →+* D) :
    (x.map σ).affPt = (x.affPt.map σ).cast (Sp.pt_map ..) :=
  Subtype.ext (pt_map ..)

lemma affPt_comp (x : Sol ι B) (f : A →ₐ[R] B) :
    (x.comp f).affPt = (affMap f).pt x.affPt :=
  Subtype.ext (pt_comp ..)

lemma affPt_ofEq (x : Sol ι A) {ι' : R →+* C} (e : ι = ι') :
    (x.ofEq e).affPt = x.affPt.cast (congrArg Sp.pt e) := rfl

variable {S : Type u} [CommRing S] [Algebra R S] {σ : S →+* C}

lemma affPt_restrictTensor (x : Sol σ (S ⊗[R] A)) :
    x.restrictTensor.affPt = ((affCart R S A).pt x.affPt).cast (by simp) := by
  apply Subtype.ext
  change x.restrictTensor.pt = (Sp.map _).pt x.pt
  rw [Sp.map_pt, toRingHom_pt]
  rfl

end

open Analytic
variable {R A : Type} [CommRing R] [CommRing A]
  [Algebra R A] [Algebra.FiniteType R A] {ι : R →+* ℂ}

theorem regAt_affPt {k : Reg} (x : Sol ι A) : RegAt k affPt x :=
  regAt_ptEquiv _

theorem continuous_affPt : Continuous (affPt : Sol ι A → _) :=
  (ptHomeo ι A).continuous

/-- `ptHomeo` with SFT codomain. -/
def affPtHomeo (ι : R →+* ℂ) (A : Type) [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] : Sol ι A ≃ₜ (aff R A).pt (Sp.pt ι) :=
  ptHomeo ι A

lemma affPtHomeo_apply (x : Sol ι A) : affPtHomeo ι A x = x.affPt := rfl

@[simp] lemma affPt_affPtHomeo_symm (x : (aff R A).pt (Sp.pt ι)) :
    ((affPtHomeo ι A).symm x).affPt = x :=
  (affPtHomeo ..).apply_symm_apply _

@[simp] lemma affPtHomeo_symm_affPt (x : Sol ι A) : (affPtHomeo ι A).symm x.affPt = x :=
  (affPtHomeo ..).symm_apply_apply _

end OAI.NumberTheory.Transcendence.Sol

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.An.Arrow
section

/-! # Bundled analytic arrow of an SFT morphism -/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y Z W : SFT S}

/-- The induced continuous map on analytic fibers. -/
abbrev Hom.an (f : X ⟶ Y) (s : S.pt ℂ) : C(X.pt s, Y.pt s) :=
  ⟨f.pt, f.hom.continuous_an f.over⟩

lemma Hom.an_apply (f : X ⟶ Y) (s : S.pt ℂ) (x : X.pt s) :
    f.an s x = f.pt x := rfl

@[simp] lemma id_an (X : SFT S) (s : S.pt ℂ) :
    Hom.an (𝟙 X) s = .id (X.pt s) :=
  ContinuousMap.ext pt_id

@[simp] lemma comp_an (f : X ⟶ Y) (g : Y ⟶ Z) (s : S.pt ℂ) :
    (f ≫ g).an s = (g.an s).comp (f.an s) :=
  ContinuousMap.ext (pt_comp f g)

lemma an_comm (s : S.pt ℂ) {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ W} {v : W ⟶ Z}
    (e : f ≫ g = u ≫ v) :
    (g.an s).comp (f.an s) = (v.an s).comp (u.an s) := by
  rw [← comp_an, ← comp_an, e]

end AlgebraicGeometry.SFT

end
end
end
