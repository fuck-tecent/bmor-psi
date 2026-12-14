import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part057PushTop

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.QC.Defs
section

/-!
# Quasi-coherence on ringed spaces

Definitions for the coherent cohomology library. A module is quasi-coherent
if it can locally be presented by generators and relations (arbitrary index
sets). We also define local finite type, finite presentation and the vector
bundle condition (finite locally free, not necessarily constant rank).

`GenOn`, `PresOn` and `FreeOn` describe generators, presentations and frames
on a set. They record index types, not cardinalities. Use them primarily on
**open** sets, where the meaning is standard.
`GenAt`, etc., mean the condition holds on some neighborhood; `FreeAt`
must not be confused with freeness at a single stalk.

We implement generators/relations by morphisms from free sheaves. The free
sheaf morphism API and more results about these notions are in subsequent files.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]

namespace RingSh

variable (R : RingSh (TopSite X)) (ι : Type*)

namespace Free

/-- Regularity for the free module on an index set. Besides coordinatewise
regularity we ask for a fixed finite bound on the supports locally. -/
def RegAt (x : X) (s : ∀ y, ι →₀ R y) : Prop :=
  (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
    ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I

lemma regAt_zero {x : X} : RegAt R ι x 0 :=
  ⟨fun _ ↦ R.regAt_zero x, ∅, by simp⟩

variable {R ι}

lemma RegAt.add {x : X} {s t : ∀ y, ι →₀ R y}
    (hs : RegAt R ι x s) (ht : RegAt R ι x t) :
    RegAt R ι x (s + t) := by
  classical
  obtain ⟨hs₁, I, hI⟩ := hs
  obtain ⟨ht₁, J, hJ⟩ := ht
  refine ⟨fun i ↦ (hs₁ i).add (ht₁ i), I ∪ J, ?_⟩
  filter_upwards [hI, hJ] with y hI' hJ'
    using Finsupp.support_add.trans (Finset.union_subset_union hI' hJ')

lemma regAt_single {x : X} {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    RegAt R ι x (fun y ↦ Finsupp.single i (a y)) := by
  classical
  refine ⟨fun j ↦ ?_, {i}, Eventually.of_forall fun _ ↦ Finsupp.support_single_subset⟩
  by_cases h : i = j
  · simpa [h]
  · simpa [Finsupp.single_apply, h] using! R.regAt_zero x

lemma RegAt.eventually_support {x : X} {s : ∀ y, ι →₀ R y} (hs : RegAt R ι x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support := by
  obtain ⟨hs, I, hI⟩ := hs
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, s x i = 0 → s y i = 0 :=
    (eventually_all_finset _).mpr fun i _ ↦ eventually_all.mpr fun e ↦
      (hs i).eventuallyEq (R.regAt_zero x) e
  filter_upwards [hI, h] with y hI' h'
  intro i hi
  exact Finsupp.mem_support_iff.mpr (mt (h' i (hI' hi)) (Finsupp.mem_support_iff.mp hi))

variable (R ι)

def germs : ModSh.GermData R (fun y ↦ ι →₀ R y) where
  RegAt := RegAt R ι
  zero := regAt_zero R ι
  add := RegAt.add
  neg := by
    rintro x s ⟨hs, I, hI⟩
    exact ⟨fun i ↦ (hs i).neg, I, by simpa using hI⟩
  smul := by
    rintro x a s ha ⟨hs, I, hI⟩
    exact ⟨fun i ↦ ha.smul (hs i), I, hI.mono fun _ h ↦ Finsupp.support_smul.trans h⟩
  congr := by
    rintro x s t ⟨hs, I, hI⟩ e
    exact ⟨fun i ↦ (hs i).congr (e.mono fun _ e' ↦ DFunLike.congr_fun e' i),
      I, (e.and hI).mono fun _ h ↦ h.1 ▸ h.2⟩
  eventually := by
    rintro x s ⟨hs, I, hI⟩
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, R.RegAt y (fun z ↦ s z i) :=
      (eventually_all_finset _).mpr fun i _ ↦ (hs i).eventually
    filter_upwards [eventually_eventually_nhds.mpr hI, h] with y hI' h'
    refine ⟨fun i ↦ ?_, I, hI'⟩
    by_cases hi : i ∈ I
    · exact h' i hi
    exact (R.regAt_zero y).congr (hI'.mono fun z hz ↦
      (Finsupp.notMem_support_iff.mp (mt (@hz i) hi)).symm)
  exists_regAt {x} v := by
    induction v using Finsupp.induction with
    | zero => exact ⟨_, regAt_zero R ι, rfl⟩
    | single_add i a v _ _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨b, hb, rfl⟩ := R.exists_regAt a
      exact ⟨_, (regAt_single hb i).add hs, rfl⟩
  local_eq {x s t} hs ht e := by
    have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ (s x).support, s y i = t y i :=
      (eventually_all_finset _).mpr fun i _ ↦
        (hs.1 i).eventuallyEq (ht.1 i) (DFunLike.congr_fun e i)
    filter_upwards [hs.eventually_support, ht.eventually_support, h] with y hs' ht' h'
    rw [← e] at ht'
    ext i
    by_cases hi : i ∈ (s x).support
    · exact h' i hi
    exact (Finsupp.notMem_support_iff.mp (mt (@hs' i) hi)).trans
      (Finsupp.notMem_support_iff.mp (mt (@ht' i) hi)).symm

end Free

/-- The free sheaf on the index set `ι`, with stalks modeled by `Finsupp`. -/
def free : ModSh R :=
  -- Reducible stalk (so the Finsupp coercion, operations, etc., work smoothly).
  { (Free.germs R ι).modSh with
    stalk := fun x ↦ ι →₀ R x
    instAddCommGroup := fun _ ↦ inferInstance
    instModule := fun _ ↦ inferInstance }

variable {R ι}

lemma free_regAt_iff {x : X} {s : ∀ y, ι →₀ R y} :
    (R.free ι).RegAt x s ↔
      (∀ i, R.RegAt x (fun y ↦ s y i)) ∧
        ∃ I : Finset ι, ∀ᶠ y in 𝓝 x, (s y).support ⊆ I :=
  (Free.germs R ι).regAt_modSh

end RingSh

namespace ModSh

variable {R : RingSh.{0,u} (TopSite X)} (M : ModSh.{0,u,v} R)

/-- Regularity of a morphism on a neighborhood of `x`. -/
def HomRegAt (N : ModSh R) (x : X) (f : ∀ y, M y →ₗ[R y] N y) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ ⦃s⦄, M.RegAt y s → N.RegAt y (fun z ↦ f z (s z))

/-- Generated on `U` with generator index set `ι`. -/
def GenOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Surjective (g y)

/-- Presented on `U` with generators `ι` and relations `κ`. -/
def PresOn (U : Set X) (ι κ : Type*) : Prop :=
  ∃ (g : ∀ y, (ι →₀ R y) →ₗ[R y] M y)
    (f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)),
    (R.free ι).HomRegOn M U g ∧
    (R.free κ).HomRegOn (R.free ι) U f ∧
    (∀ y ∈ U, Surjective (g y)) ∧
    (∀ y ∈ U, Function.Exact (f y) (g y))

/-- Free on `U` with basis indexed by `ι`. -/
def FreeOn (U : Set X) (ι : Type*) : Prop :=
  ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
    (R.free ι).HomRegOn M U g ∧
    ∀ y ∈ U, Bijective (g y)

def GenAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.GenOn U ι

def PresAt (x : X) (ι κ : Type*) : Prop := ∃ U ∈ 𝓝 x, M.PresOn U ι κ

/-- Free on a neighborhood. -/
def FreeAt (x : X) (ι : Type*) : Prop := ∃ U ∈ 𝓝 x, M.FreeOn U ι

def QCAt (x : X) : Prop := ∃ ι κ : Type (max u v), M.PresAt x ι κ

def FTAt (x : X) : Prop := ∃ ι : Type, Finite ι ∧ M.GenAt x ι

def FPAt (x : X) : Prop := ∃ ι κ : Type, Finite ι ∧ Finite κ ∧ M.PresAt x ι κ

def VBAt (x : X) : Prop := ∃ ι : Type, Finite ι ∧ M.FreeAt x ι

/-- Quasi-coherent, i.e. locally presented. The bound on the index universes
imposes no restriction (see the resizing lemma). -/
def QC : Prop := ∀ x, M.QCAt x

/-- Of finite type (locally finitely generated). -/
def FT : Prop := ∀ x, M.FTAt x

/-- Of finite presentation. -/
def FP : Prop := ∀ x, M.FPAt x

/-- Vector bundle (finite locally free). -/
def VB : Prop := ∀ x, M.VBAt x

/-- The stalks on `U` are generated by global sections over `U`. -/
def GeneratedOn (U : Set X) : Prop :=
  ∀ x ∈ U, Submodule.span (R x) {m | ∃ s, M.RegOn U s ∧ s x = m} = ⊤

def Generated : Prop := M.GeneratedOn Set.univ

/-- Denominator-clearing condition for `t`. This will apply to regular `t`,
QC `M`, and `U` a qcqs open of a scheme. -/
structure Extends (U : Set X) (t : R.Raw) : Prop where
  kill {s} : M.RegOn U s → (∀ x ∈ U, IsUnit (t x) → s x = 0) →
    ∃ n : ℕ, ∀ x ∈ U, (t x) ^ n • s x = 0
  extend {s} : M.RegOn {x ∈ U | IsUnit (t x)} s →
    ∃ (n : ℕ) (r : M.Raw), M.RegOn U r ∧
      ∀ x ∈ U, IsUnit (t x) → r x = (t x) ^ n • s x

/-! ## Local morphism API -/

lemma homRegAt_id (x : X) : M.HomRegAt M x (fun _ ↦ .id) :=
  Eventually.of_forall fun _ _ hs ↦ hs

lemma homRegAt_zero (N : ModSh R) (x : X) : M.HomRegAt N x 0 :=
  Eventually.of_forall fun _ _ _ ↦ N.regAt_zero _

variable {M} {x : X} {U V : Set X}

section

variable {N P : ModSh R} {f g : ∀ y, M y →ₗ[R y] N y} {s : M.Raw} {a : R.Raw}

lemma Hom.homRegAt (f : M.Hom N) (x : X) : M.HomRegAt N x f :=
  Eventually.of_forall fun _ _ hs ↦ f.regAt hs

lemma HomRegOn.homRegAt (h : M.HomRegOn N U f) (hx : U ∈ 𝓝 x) :
    M.HomRegAt N x f :=
  mem_of_superset hx fun _ hy _ hs ↦ h hy hs

namespace HomRegAt

variable (hf : M.HomRegAt N x f)
include hf

lemma homRegOn : ∃ U ∈ 𝓝 x, M.HomRegOn N U f :=
  ⟨_, hf, fun _ hy ↦ hy⟩

lemma eventually : ∀ᶠ y in 𝓝 x, M.HomRegAt N y f :=
  eventually_eventually_nhds.mpr hf

lemma regAt (hs : M.RegAt x s) : N.RegAt x (fun y ↦ f y (s y)) :=
  hf.self_of_nhds hs

lemma add (hg : M.HomRegAt N x g) : M.HomRegAt N x (f + g) := by
  filter_upwards [hf, hg] with y h k s hs using (h hs).add (k hs)

lemma neg : M.HomRegAt N x (-f) :=
  hf.mono fun _ h _ hs ↦ (h hs).neg

lemma sub (hg : M.HomRegAt N x g) : M.HomRegAt N x (f - g) := by
  filter_upwards [hf, hg] with y h k s hs using (h hs).sub (k hs)

lemma smul (ha : R.RegAt x a) : M.HomRegAt N x (a • f) := by
  filter_upwards [hf, ha.eventually] with y h k s hs using k.smul (h hs)

lemma comp {g : ∀ y, P y →ₗ[R y] M y} (hg : P.HomRegAt M x g) :
    P.HomRegAt N x (fun y ↦ (f y).comp (g y)) := by
  filter_upwards [hf, hg] with y h k s hs using h (k hs)

lemma congr (e : ∀ᶠ y in 𝓝 x, f y = g y) : M.HomRegAt N x g := by
  filter_upwards [hf, eventually_eventually_nhds.mpr e] with y h e' s hs
  exact (h hs).congr (e'.mono fun _ h' ↦ DFunLike.congr_fun h' _)

lemma reflect (hi : ∀ᶠ y in 𝓝 x, Injective (f y)) (hs : N.RegAt x (fun y ↦ f y (s y))) :
    M.RegAt x s :=
  Sheets.regAt_reflect hf.self_of_nhds hi hs

end HomRegAt

lemma HomRegOn.of_comp_injective {g : ∀ y, P y →ₗ[R y] M y}
    (hf : M.HomRegOn N U f)
    (hi : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, Injective (f y))
    (hc : P.HomRegOn N U (fun y ↦ (f y).comp (g y))) :
    P.HomRegOn M U g :=
  fun _ hx _ hs ↦ hf.reflect hx (hi _ hx) (hc hx hs)

lemma HomRegAt.of_comp_injective {g : ∀ y, P y →ₗ[R y] M y}
    (hf : M.HomRegAt N x f)
    (hi : ∀ᶠ y in 𝓝 x, Injective (f y))
    (hc : P.HomRegAt N x (fun y ↦ (f y).comp (g y))) :
    P.HomRegAt M x g := by
  filter_upwards [hf.eventually, eventually_eventually_nhds.mpr hi, hc]
    with y h i k s hs using h.reflect i (k hs)

lemma HomRegOn.of_comp_surjective {g : ∀ y, N y →ₗ[R y] P y}
    (hf : M.HomRegOn N U f)
    (hs : ∀ x ∈ U, Surjective (f x))
    (hc : M.HomRegOn P U (fun y ↦ (g y).comp (f y))) :
    N.HomRegOn P U g := by
  intro x hx t ht
  obtain ⟨m, hm⟩ := hs x hx (t x)
  obtain ⟨s, hs', rfl⟩ := M.exists_regAt m
  exact (hc hx hs').congr (((hf hx hs').eventuallyEq ht hm).mono
    fun y hy ↦ congrArg (g y) hy)

lemma HomRegAt.of_comp_surjective {g : ∀ y, N y →ₗ[R y] P y}
    (hf : M.HomRegAt N x f)
    (hs : ∀ᶠ y in 𝓝 x, Surjective (f y))
    (hc : M.HomRegAt P x (fun y ↦ (g y).comp (f y))) :
    N.HomRegAt P x g := by
  obtain ⟨U, hU, hf'⟩ := hf.homRegOn
  obtain ⟨V, hV, hc'⟩ := hc.homRegOn
  refine HomRegOn.homRegAt ?_ (inter_mem (inter_mem hU hV) hs)
  exact (hf'.mono (show (U ∩ V) ∩ {y | Surjective (f y)} ⊆ U from fun _ h ↦ h.1.1)).of_comp_surjective (fun _ h ↦ h.2)
    (hc'.mono (fun _ h ↦ h.1.2))

lemma HomRegOn.exists_inverse (hf : M.HomRegOn N U f) (hU : IsOpen U)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    ∃ g : ∀ y, N y →ₗ[R y] M y, N.HomRegOn M U g ∧
      ∀ y ∈ U, LeftInverse (g y) (f y) ∧ RightInverse (g y) (f y) := by
  have h (y : X) (hy : y ∈ U) :
      ∃ g : N y →ₗ[R y] M y, LeftInverse g (f y) ∧ RightInverse g (f y) := by
    let e := LinearEquiv.ofBijective (f y) (hb y hy)
    exact ⟨e.symm.toLinearMap, e.left_inv, e.right_inv⟩
  choose! g hg using h
  refine ⟨g, hf.of_comp_surjective (fun y hy ↦ (hb y hy).2) ?_, hg⟩
  exact (M.homRegOn_id U).congr_of_isOpen hU fun y hy ↦
    LinearMap.ext fun _ ↦ ((hg y hy).1 _).symm

lemma HomRegAt.exists_inverse (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    ∃ g : ∀ y, N y →ₗ[R y] M y, N.HomRegAt M x g ∧
      ∀ᶠ y in 𝓝 x, LeftInverse (g y) (f y) ∧ RightInverse (g y) (f y) := by
  obtain ⟨U, hU, hf'⟩ := hf.homRegOn
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.mp (inter_mem hU hb)
  obtain ⟨g, hg, he⟩ := (hf'.mono fun y hy ↦ (hV hy).1).exists_inverse hVo
    fun y hy ↦ (hV hy).2
  exact ⟨g, hg.homRegAt (hVo.mem_nhds hx),
    mem_of_superset (hVo.mem_nhds hx) fun _ hy ↦ he _ hy⟩

end

/-! ## Basic locality lemmas -/

variable {ι κ : Type*}

lemma GenOn.mono (h : M.GenOn U ι) (h' : V ⊆ U) : M.GenOn V ι := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hs y (h' hy)⟩

lemma PresOn.mono (h : M.PresOn U ι κ) (h' : V ⊆ U) : M.PresOn V ι κ := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  exact ⟨g, f, hg.mono h', hf.mono h', fun y hy ↦ hs y (h' hy), fun y hy ↦ he y (h' hy)⟩

lemma FreeOn.mono (h : M.FreeOn U ι) (h' : V ⊆ U) : M.FreeOn V ι := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg.mono h', fun y hy ↦ hb y (h' hy)⟩

lemma GeneratedOn.mono (h : M.GeneratedOn U) (h' : V ⊆ U) : M.GeneratedOn V := by
  intro x hx
  refine top_unique ((h x (h' hx)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, hs, e⟩
  exact ⟨s, hs.mono h', e⟩

lemma PresOn.genOn (h : M.PresOn U ι κ) : M.GenOn U ι := by
  obtain ⟨g, _, hg, _, hs, _⟩ := h
  exact ⟨g, hg, hs⟩

lemma FreeOn.genOn (h : M.FreeOn U ι) : M.GenOn U ι := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, hg, fun y hy ↦ (hb y hy).2⟩

lemma FreeOn.presOn (h : M.FreeOn U ι) (κ : Type*) : M.PresOn U ι κ := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨g, 0, hg, homRegOn_zero .., fun y hy ↦ (hb y hy).2,
    fun y hy ↦ (LinearMap.exact_zero_iff_injective ..).mpr (hb y hy).1⟩

lemma PresAt.genAt (h : M.PresAt x ι κ) : M.GenAt x ι := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.genOn⟩

lemma FreeAt.genAt (h : M.FreeAt x ι) : M.GenAt x ι := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.genOn⟩

lemma FreeAt.presAt (h : M.FreeAt x ι) (κ : Type*) : M.PresAt x ι κ := by
  obtain ⟨U, hx, h⟩ := h
  exact ⟨U, hx, h.presOn κ⟩

lemma FPAt.ftAt (h : M.FPAt x) : M.FTAt x := by
  obtain ⟨ι, _, hι, _, h⟩ := h
  exact ⟨ι, hι, h.genAt⟩

lemma VBAt.fpAt (h : M.VBAt x) : M.FPAt x := by
  obtain ⟨ι, hι, h⟩ := h
  exact ⟨ι, ι, hι, hι, h.presAt ι⟩

lemma VBAt.ftAt (h : M.VBAt x) : M.FTAt x := h.fpAt.ftAt

lemma FP.ft (h : M.FP) : M.FT := fun x ↦ (h x).ftAt
lemma VB.fp (h : M.VB) : M.FP := fun x ↦ (h x).fpAt
lemma VB.ft (h : M.VB) : M.FT := h.fp.ft

lemma GenAt.eventually (h : M.GenAt x ι) : ∀ᶠ y in 𝓝 x, M.GenAt y ι := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma PresAt.eventually (h : M.PresAt x ι κ) : ∀ᶠ y in 𝓝 x, M.PresAt y ι κ := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma FreeAt.eventually (h : M.FreeAt x ι) : ∀ᶠ y in 𝓝 x, M.FreeAt y ι := by
  obtain ⟨U, hx, hU⟩ := h
  exact (eventually_mem_nhds_iff.mpr hx).mono fun _ hy ↦ ⟨U, hy, hU⟩

lemma QCAt.eventually (h : M.QCAt x) : ∀ᶠ y in 𝓝 x, M.QCAt y := by
  obtain ⟨ι, κ, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, κ, hy⟩

lemma FTAt.eventually (h : M.FTAt x) : ∀ᶠ y in 𝓝 x, M.FTAt y := by
  obtain ⟨ι, hι, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, hι, hy⟩

lemma FPAt.eventually (h : M.FPAt x) : ∀ᶠ y in 𝓝 x, M.FPAt y := by
  obtain ⟨ι, κ, hι, hκ, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, κ, hι, hκ, hy⟩

lemma VBAt.eventually (h : M.VBAt x) : ∀ᶠ y in 𝓝 x, M.VBAt y := by
  obtain ⟨ι, hι, h'⟩ := h
  exact h'.eventually.mono fun _ hy ↦ ⟨ι, hι, hy⟩

lemma genAt_iff :
    M.GenAt x ι ↔
      ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
        (R.free ι).HomRegAt M x g ∧ ∀ᶠ y in 𝓝 x, Surjective (g y) := by
  constructor
  · rintro ⟨U, hU, g, hg, hs⟩
    exact ⟨g, hg.homRegAt hU, mem_of_superset hU fun _ hy ↦ hs _ hy⟩
  · rintro ⟨g, hg, hs⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    exact ⟨_, inter_mem hU hs, g, hg'.mono Set.inter_subset_left, fun _ hy ↦ hy.2⟩

lemma freeAt_iff :
    M.FreeAt x ι ↔
      ∃ g : ∀ y, (ι →₀ R y) →ₗ[R y] M y,
        (R.free ι).HomRegAt M x g ∧ ∀ᶠ y in 𝓝 x, Bijective (g y) := by
  constructor
  · rintro ⟨U, hU, g, hg, hb⟩
    exact ⟨g, hg.homRegAt hU, mem_of_superset hU fun _ hy ↦ hb _ hy⟩
  · rintro ⟨g, hg, hb⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    exact ⟨_, inter_mem hU hb, g, hg'.mono Set.inter_subset_left, fun _ hy ↦ hy.2⟩

lemma presAt_iff :
    M.PresAt x ι κ ↔
      ∃ (g : ∀ y, (ι →₀ R y) →ₗ[R y] M y)
        (f : ∀ y, (κ →₀ R y) →ₗ[R y] (ι →₀ R y)),
        (R.free ι).HomRegAt M x g ∧
        (R.free κ).HomRegAt (R.free ι) x f ∧
        (∀ᶠ y in 𝓝 x, Surjective (g y)) ∧
        (∀ᶠ y in 𝓝 x, Function.Exact (f y) (g y)) := by
  constructor
  · rintro ⟨U, hU, g, f, hg, hf, hs, he⟩
    exact ⟨g, f, hg.homRegAt hU, hf.homRegAt hU,
      mem_of_superset hU fun _ hy ↦ hs _ hy,
      mem_of_superset hU fun _ hy ↦ he _ hy⟩
  · rintro ⟨g, f, hg, hf, hs, he⟩
    obtain ⟨U, hU, hg'⟩ := hg.homRegOn
    obtain ⟨V, hV, hf'⟩ := hf.homRegOn
    exact ⟨_, inter_mem (inter_mem hU hV) (inter_mem hs he), g, f,
      hg'.mono (fun _ h ↦ h.1.1), hf'.mono (fun _ h ↦ h.1.2),
      fun _ h ↦ h.2.1, fun _ h ↦ h.2.2⟩

end ModSh
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.QC.Free
section

/-!
# Free sheaf API

Maps from a free sheaf are regular iff their columns are regular.
We include a criterion for testing properties of germs on generators.
Then basic generator/presentation methods including changing universes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

universe u v

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh.{0,u} (TopSite X)} {M : ModSh.{0,u,v} R} {N : ModSh R}
variable {x : X} {U : Set X} {ι κ ι' κ' : Type*}

namespace ModSh

/-- Induct on a regular germ in a span. The predicate is on raw sections;
it can depend on regularity by using a conclusion of the form `RegAt ... → ...`. -/
lemma regAt_span_induction (P : M.Raw → Prop) {s : M.Raw} (hs : M.RegAt x s)
    {S : Set (M x)} (h : s x ∈ Submodule.span (R x) S)
    (mem : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ P t)
    (congr : ∀ s t, M.RegAt x s → (∀ᶠ y in 𝓝 x, s y = t y) → P s → P t)
    (zero : P 0)
    (add : ∀ s t, M.RegAt x s → M.RegAt x t → P s → P t → P (s + t))
    (smul : ∀ a s, R.RegAt x a → M.RegAt x s → P s → P (a • s)) :
    P s := by
  have hex (m : M x) (hm : m ∈ Submodule.span (R x) S) :
      ∃ t, M.RegAt x t ∧ t x = m ∧ P t := by
    induction hm using Submodule.span_induction with
    | mem m hm => exact mem m hm
    | zero => exact ⟨0, M.regAt_zero x, rfl, zero⟩
    | add _ _ _ _ ih jh =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl, pt⟩ := jh
      exact ⟨s + t, hs.add ht, rfl, add s t hs ht ps pt⟩
    | smul a _ _ ih =>
      obtain ⟨s, hs, rfl, ps⟩ := ih
      obtain ⟨t, ht, rfl⟩ := R.exists_regAt a
      exact ⟨t • s, ht.smul hs, rfl, smul t s ht hs ps⟩
  obtain ⟨t, ht, e, pt⟩ := hex _ h
  exact congr t s ht (ht.eventuallyEq hs e) pt

lemma regAt_apply_of_span {f : ∀ y, M y →ₗ[R y] N y} {S : Set (M x)}
    {s : M.Raw} (hs : M.RegAt x s) (h : s x ∈ Submodule.span (R x) S)
    (hf : ∀ m ∈ S, ∃ t, M.RegAt x t ∧ t x = m ∧ N.RegAt x (fun y ↦ f y (t y))) :
    N.RegAt x (fun y ↦ f y (s y)) := by
  refine regAt_span_induction (fun s ↦ N.RegAt x (fun y ↦ f y (s y))) hs h hf
    (fun _ _ _ e ht ↦ ht.congr (e.mono fun y hy ↦ congrArg (f y) hy)) ?_
    (fun s t _ _ hs ht ↦ ?_) (fun a s ha _ hs ↦ ?_)
  · simpa using! N.regAt_zero x
  · simpa using! hs.add ht
  · simpa using! ha.smul hs

lemma homRegOn_of_span {f : ∀ y, M y →ₗ[R y] N y} {s : ι → M.Raw}
    (hs : ∀ i, M.RegOn U (s i))
    (hg : ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤)
    (hf : ∀ i, N.RegOn U (fun y ↦ f y (s i y))) :
    M.HomRegOn N U f := by
  intro x hx _ ht
  refine regAt_apply_of_span ht ((hg x hx).ge Submodule.mem_top) ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i hx, rfl, hf i hx⟩

end ModSh

namespace QC

variable {A P : Type*} [Semiring A] [AddCommMonoid P]

lemma free_ext {B : Type*} [Semiring B] [Module B P] {σ : A →+* B}
    {f g : (ι →₀ A) →ₛₗ[σ] P}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) :
    f = g := by
  ext i
  exact h i

variable [Module A P]

lemma linearCombination_columns (f : (ι →₀ A) →ₗ[A] P) :
    Finsupp.linearCombination A (fun i ↦ f (Finsupp.single i 1)) = f :=
  free_ext fun _ ↦ by simp

lemma span_columns (f : (ι →₀ A) →ₗ[A] P) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = LinearMap.range f := by
  rw [← Finsupp.range_linearCombination, linearCombination_columns]

lemma span_columns_top {f : (ι →₀ A) →ₗ[A] P} (hf : Surjective f) :
    Submodule.span A (Set.range (fun i ↦ f (Finsupp.single i 1))) = ⊤ := by
  rwa [span_columns, LinearMap.range_eq_top]

lemma span_generators :
    Submodule.span A (Set.range (fun i : ι ↦ Finsupp.single i (1 : A))) = ⊤ :=
  span_columns_top (f := LinearMap.id) surjective_id

end QC

namespace RingSh

lemma free_regAt_single {a : R.Raw} (ha : R.RegAt x a) (i : ι) :
    (R.free ι).RegAt x (fun y ↦ Finsupp.single i (a y)) :=
  free_regAt_iff.mpr (Free.regAt_single ha i)

variable (R) in
lemma free_regAt_single_one (x : X) (i : ι) :
    (R.free ι).RegAt x (fun _ ↦ Finsupp.single i 1) :=
  free_regAt_single (R.regAt_one x) i

variable (R) in
lemma free_regOn_single_one (U : Set X) (i : ι) :
    (R.free ι).RegOn U (fun _ ↦ Finsupp.single i 1) :=
  fun x _ ↦ R.free_regAt_single_one x i

lemma free_eventually_support {s : ∀ y, ι →₀ R y} (hs : (R.free ι).RegAt x s) :
    ∀ᶠ y in 𝓝 x, (s y).support ⊆ (s x).support :=
  Free.RegAt.eventually_support (free_regAt_iff.mp hs)

lemma free_regAt_iff_of_finite [Finite ι] {s : ∀ y, ι →₀ R y} :
    (R.free ι).RegAt x s ↔ ∀ i, R.RegAt x (fun y ↦ s y i) := by
  let := Fintype.ofFinite ι
  rw [free_regAt_iff]
  exact and_iff_left ⟨Finset.univ, Eventually.of_forall fun _ ↦ Finset.subset_univ _⟩

end RingSh

open QC

namespace ModSh

section

variable {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}

lemma HomRegOn.column (hf : (R.free ι).HomRegOn M U f) (i : ι) :
    M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regOn (R.free_regOn_single_one U i)

lemma HomRegAt.column (hf : (R.free ι).HomRegAt M x f) (i : ι) :
    M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) :=
  hf.regAt (R.free_regAt_single_one x i)

lemma homRegOn_from_free_iff :
    (R.free ι).HomRegOn M U f ↔
      ∀ i, M.RegOn U (fun y ↦ f y (Finsupp.single i 1)) :=
  ⟨HomRegOn.column,
    homRegOn_of_span (R.free_regOn_single_one U) (fun _ _ ↦ span_generators)⟩

lemma homRegAt_from_free_iff [Finite ι] :
    (R.free ι).HomRegAt M x f ↔
      ∀ i, M.RegAt x (fun y ↦ f y (Finsupp.single i 1)) := by
  refine ⟨HomRegAt.column, fun h ↦ ?_⟩
  refine HomRegOn.homRegAt ?_ (eventually_all.mpr fun i ↦ (h i).eventually)
  exact homRegOn_from_free_iff.mpr fun i _ hx ↦ hx i

lemma homRegOn_linearCombination {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegOn U (fun y ↦ s y i)) :
    (R.free ι).HomRegOn M U (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegOn_from_free_iff.mpr fun i ↦ by simpa using hs i

lemma homRegAt_linearCombination [Finite ι] {s : ∀ y, ι → M y}
    (hs : ∀ i, M.RegAt x (fun y ↦ s y i)) :
    (R.free ι).HomRegAt M x (fun y ↦ Finsupp.linearCombination (R y) (s y)) :=
  homRegAt_from_free_iff.mpr fun i ↦ by simpa using hs i

end

lemma genOn_iff_span :
    M.GenOn U ι ↔ ∃ s : ι → M.Raw, (∀ i, M.RegOn U (s i)) ∧
      ∀ x ∈ U, Submodule.span (R x) (Set.range (fun i ↦ s i x)) = ⊤ := by
  constructor
  · rintro ⟨f, hf, hs⟩
    exact ⟨_, hf.column, fun x hx ↦ span_columns_top (hs x hx)⟩
  · rintro ⟨s, hs, hg⟩
    exact ⟨fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ s i y),
      homRegOn_linearCombination hs,
      fun x hx ↦ (span_range_eq_top_iff_surjective_finsuppLinearCombination _).mp (hg x hx)⟩

lemma GenOn.generatedOn (h : M.GenOn U ι) : M.GeneratedOn U := by
  obtain ⟨s, hs, hg⟩ := genOn_iff_span.mp h
  intro x hx
  refine top_unique ((hg x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i, rfl⟩
  exact ⟨_, hs i, rfl⟩

lemma GeneratedOn.genOn (h : M.GeneratedOn U) :
    M.GenOn U {s // M.RegOn U s} := by
  refine genOn_iff_span.mpr ⟨Subtype.val, Subtype.property, fun x hx ↦ ?_⟩
  refine top_unique ((h x hx).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨⟨s, hs⟩, rfl⟩

lemma GenOn.of_surjective (h : M.GenOn U ι) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegOn N U f) (hs : ∀ x ∈ U, Surjective (f x)) :
    N.GenOn U ι := by
  obtain ⟨g, hg, hg'⟩ := h
  exact ⟨_, hf.comp hg, fun x hx ↦ (hs x hx).comp (hg' x hx)⟩

lemma GeneratedOn.of_surjective (h : M.GeneratedOn U) {f : ∀ y, M y →ₗ[R y] N y}
    (hf : M.HomRegOn N U f) (hs : ∀ x ∈ U, Surjective (f x)) :
    N.GeneratedOn U :=
  (h.genOn.of_surjective hf hs).generatedOn

end ModSh

/-! ## Changing generator and relation sets -/

namespace QC

lemma exact_post_of_exact_pre {A B C D : Type*} [Zero D]
    {f : A → B} {p : B → C} {g : C → D}
    (hp : Surjective p) (h : Exact f (g ∘ p)) :
    Exact (p ∘ f) g := by
  rintro c
  constructor
  · obtain ⟨b, rfl⟩ := hp c
    intro e
    obtain ⟨a, rfl⟩ := (h b).mp e
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact h.apply_apply_eq_zero a

lemma surjective_lmapDomain (A : Type*) [Semiring A] {e : ι → κ} (h : Surjective e) :
    Surjective (Finsupp.lmapDomain A A e) :=
  Finsupp.mapDomain_surjective h

end QC

namespace ModSh

lemma homRegOn_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  convert! R.free_regOn_single_one U (e i) using 1
  apply iff_of_eq; apply congrArg ((R.free κ).RegOn U); funext y
  exact Finsupp.mapDomain_single

lemma homRegAt_lmapDomain (e : ι → κ) :
    (R.free ι).HomRegAt (R.free κ) x (fun y ↦ Finsupp.lmapDomain (R y) (R y) e) :=
  (homRegOn_lmapDomain e).homRegAt univ_mem

/-- Remove duplicate columns of a presentation matrix. -/
lemma HomRegOn.dedup {f : ∀ y, (ι →₀ R y) →ₗ[R y] M y}
    (hf : (R.free ι).HomRegOn M U f) :
    ∃ (ι' : Type (max u v)) (e : ι → ι') (f' : ∀ y, (ι' →₀ R y) →ₗ[R y] M y),
      Surjective e ∧ (R.free ι').HomRegOn M U f' ∧
      ∀ y, f y = (f' y).comp (Finsupp.lmapDomain (R y) (R y) e) := by
  let s : ι → M.Raw := fun i y ↦ f y (Finsupp.single i 1)
  let ι' := ULift.{u} (Set.range s)
  let e : ι → ι' := fun i ↦ ⟨⟨s i, i, rfl⟩⟩
  refine ⟨ι', e, fun y ↦ Finsupp.linearCombination (R y) (fun i ↦ i.down.val y), ?_,
    homRegOn_linearCombination ?_, fun y ↦ free_ext fun i ↦ ?_⟩
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_, i, rfl⟩
    exact hf.column i
  · simp [e, s]

lemma PresOn.resize (h : M.PresOn U ι κ) :
    ∃ ι' κ' : Type (max u v), M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  obtain ⟨ι', p, g', hp, hg', eg⟩ := hg.dedup
  obtain ⟨κ', q, f', hq, hf', ef⟩ := ((homRegOn_lmapDomain p).comp hf).dedup
  refine ⟨ι', κ', g', f', hg', hf', fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hs y hy
    rw [eg] at h
    exact Surjective.of_comp h
  · have h := he y hy
    rw [eg] at h
    unfold RingSh.free at *
    apply (surjective_lmapDomain (R y) hq).comp_exact_iff_exact.mp
    erw [← ef]
    rw [LinearMap.coe_comp]
    exact exact_post_of_exact_pre (surjective_lmapDomain (R y) hp) h

lemma PresAt.qcAt (h : M.PresAt x ι κ) : M.QCAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨ι', κ', h'⟩ := hU.resize
  exact ⟨ι', κ', U, hx, h'⟩

lemma FreeAt.qcAt (h : M.FreeAt x ι) : M.QCAt x := (h.presAt ι).qcAt

lemma FPAt.qcAt (h : M.FPAt x) : M.QCAt x := by
  obtain ⟨_, _, _, _, h⟩ := h
  exact h.qcAt

lemma VBAt.qcAt (h : M.VBAt x) : M.QCAt x := h.fpAt.qcAt
lemma FP.qc (h : M.FP) : M.QC := fun x ↦ (h x).qcAt
lemma VB.qc (h : M.VB) : M.QC := h.fp.qc

lemma homRegOn_domLCongr (e : ι ≃ κ) :
    (R.free ι).HomRegOn (R.free κ) U (fun _ ↦ (Finsupp.domLCongr e).toLinearMap) := by
  refine homRegOn_from_free_iff.mpr fun i ↦ ?_
  convert! R.free_regOn_single_one U (e i) using 1
  apply iff_of_eq; apply congrArg ((R.free κ).RegOn U); funext y
  exact Finsupp.domLCongr_single e i _

/-- Change index sets by equivalences. -/
lemma GenOn.reindex (h : M.GenOn U ι) (e : ι ≃ ι') : M.GenOn U ι' := by
  obtain ⟨g, hg, hs⟩ := h
  exact ⟨_, hg.comp (homRegOn_lmapDomain e.symm),
    fun y hy ↦ (hs y hy).comp (surjective_lmapDomain (R y) e.symm.surjective)⟩

lemma FreeOn.reindex (h : M.FreeOn U ι) (e : ι ≃ ι') : M.FreeOn U ι' := by
  obtain ⟨g, hg, hb⟩ := h
  exact ⟨_, hg.comp (homRegOn_domLCongr e.symm),
    fun y hy ↦ (hb y hy).comp (Finsupp.domLCongr e.symm).bijective⟩

lemma PresOn.reindex (h : M.PresOn U ι κ) (e : ι ≃ ι') (d : κ ≃ κ') :
    M.PresOn U ι' κ' := by
  obtain ⟨g, f, hg, hf, hs, he⟩ := h
  refine ⟨_, _, hg.comp (homRegOn_domLCongr e.symm),
    ((homRegOn_domLCongr e).comp hf).comp (homRegOn_lmapDomain d.symm),
    fun y hy ↦ (hs y hy).comp (Finsupp.domLCongr e.symm).surjective, fun y hy ↦ ?_⟩
  unfold RingSh.free at *
  apply (surjective_lmapDomain (R y) d.symm.surjective).comp_exact_iff_exact.mpr
  exact ((Finsupp.domLCongr e).conj_exact_iff_exact _ _).mpr (he y hy)

lemma GenAt.ftAt [Finite ι] (h : M.GenAt x ι) : M.FTAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

lemma FreeAt.vbAt [Finite ι] (h : M.FreeAt x ι) : M.VBAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨Fin n, inferInstance, U, hx, hU.reindex e⟩

lemma PresAt.fpAt [Finite ι] [Finite κ] (h : M.PresAt x ι κ) : M.FPAt x := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨n, ⟨d⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨Fin m, Fin n, inferInstance, inferInstance, U, hx, hU.reindex e d⟩

/-! ## Transport -/

section

variable {f : ∀ y, M y →ₗ[R y] N y}

lemma PresOn.of_bijective (h : M.PresOn U ι κ) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.PresOn U ι κ := by
  obtain ⟨g, r, hg, hr, hs, he⟩ := h
  exact ⟨_, r, hf.comp hg, hr, fun y hy ↦ (hb y hy).2.comp (hs y hy),
    fun y hy ↦ (hb y hy).1.comp_exact_iff_exact.mpr (he y hy)⟩

lemma FreeOn.of_bijective (h : M.FreeOn U ι) (hf : M.HomRegOn N U f)
    (hb : ∀ y ∈ U, Bijective (f y)) :
    N.FreeOn U ι := by
  obtain ⟨g, hg, hb'⟩ := h
  exact ⟨_, hf.comp hg, fun y hy ↦ (hb y hy).comp (hb' y hy)⟩

lemma GenAt.of_surjective (h : M.GenAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Surjective (f y)) :
    N.GenAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono (show (U ∩ V) ∩ {y | Surjective (f y)} ⊆ U from fun _ h ↦ h.1.1)).of_surjective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma FTAt.of_surjective (h : M.FTAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Surjective (f y)) :
    N.FTAt x := by
  obtain ⟨ι, _, h'⟩ := h
  exact (h'.of_surjective hf hb).ftAt

lemma FT.of_surjective (h : M.FT) (g : M.Hom N) (hb : ∀ y, Surjective (g y)) :
    N.FT :=
  fun x ↦ (h x).of_surjective (g.homRegAt x) (Eventually.of_forall hb)

lemma FreeAt.of_bijective (h : M.FreeAt x ι) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FreeAt x ι := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono (show (U ∩ V) ∩ {y | Bijective (f y)} ⊆ U from fun _ h ↦ h.1.1)).of_bijective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma VBAt.of_bijective (h : M.VBAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.VBAt x := by
  obtain ⟨ι, _, h'⟩ := h
  exact (h'.of_bijective hf hb).vbAt

lemma VB.of_bijective (h : M.VB) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.VB :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

lemma PresAt.of_bijective (h : M.PresAt x ι κ) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.PresAt x ι κ := by
  obtain ⟨U, hx, hU⟩ := h
  obtain ⟨V, hx', hf'⟩ := hf.homRegOn
  exact ⟨_, inter_mem (inter_mem hx hx') hb,
    (hU.mono (show (U ∩ V) ∩ {y | Bijective (f y)} ⊆ U from fun _ h ↦ h.1.1)).of_bijective (hf'.mono fun _ h ↦ h.1.2) (fun _ h ↦ h.2)⟩

lemma FPAt.of_bijective (h : M.FPAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.FPAt x := by
  obtain ⟨ι, κ, _, _, h'⟩ := h
  exact (h'.of_bijective hf hb).fpAt

lemma FP.of_bijective (h : M.FP) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.FP :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

lemma QCAt.of_bijective (h : M.QCAt x) (hf : M.HomRegAt N x f)
    (hb : ∀ᶠ y in 𝓝 x, Bijective (f y)) :
    N.QCAt x := by
  obtain ⟨ι, κ, h'⟩ := h
  exact (h'.of_bijective hf hb).qcAt

lemma QC.of_bijective (h : M.QC) (g : M.Hom N) (hb : ∀ y, Bijective (g y)) :
    N.QC :=
  fun x ↦ (h x).of_bijective (g.homRegAt x) (Eventually.of_forall hb)

end

/-! ## Examples -/

lemma freeOn_iff_subsingleton [IsEmpty ι] :
    M.FreeOn U ι ↔ ∀ x ∈ U, Subsingleton (M x) := by
  constructor
  · rintro ⟨_, _, hb⟩ x hx
    exact (hb x hx).2.subsingleton
  · intro h
    exact ⟨_, homRegOn_zero .., fun x hx ↦
      ⟨fun _ _ _ ↦ Subsingleton.elim .., fun _ ↦ ⟨0, (h x hx).allEq ..⟩⟩⟩

lemma vbAt_of_subsingleton (h : ∀ᶠ y in 𝓝 x, Subsingleton (M y)) :
    M.VBAt x :=
  ⟨Empty, inferInstance, _, h, freeOn_iff_subsingleton.mpr fun _ hy ↦ hy⟩

lemma vb_of_subsingleton (h : ∀ y, Subsingleton (M y)) : M.VB :=
  fun _ ↦ vbAt_of_subsingleton (Eventually.of_forall h)

lemma FreeOn.vb [Finite ι] (h : M.FreeOn Set.univ ι) : M.VB :=
  fun _ ↦ FreeAt.vbAt ⟨_, univ_mem, h⟩

lemma PresOn.qc (h : M.PresOn Set.univ ι κ) : M.QC :=
  fun _ ↦ PresAt.qcAt ⟨_, univ_mem, h⟩

lemma FreeOn.qc (h : M.FreeOn Set.univ ι) : M.QC := (h.presOn ι).qc

lemma homRegOn_lapply (i : ι) :
    (R.free ι).HomRegOn R.self U (fun _ ↦ Finsupp.lapply i) :=
  fun _ _ _ h ↦ (RingSh.free_regAt_iff.mp h).1 i

end ModSh

namespace RingSh

variable (R)

lemma freeOn_self (U : Set X) : R.self.FreeOn U Unit :=
  ⟨_, ModSh.homRegOn_lapply (), fun _ _ ↦ (Finsupp.uniqueAddEquiv ()).bijective⟩

lemma vb_self : R.self.VB := (R.freeOn_self _).vb

lemma generated_self : R.self.Generated := (R.freeOn_self _).genOn.generatedOn

variable (ι)

lemma freeOn_free (U : Set X) : (R.free ι).FreeOn U ι :=
  ⟨_, ModSh.homRegOn_id .., fun _ _ ↦ bijective_id⟩

lemma vb_free [Finite ι] : (R.free ι).VB := (R.freeOn_free ι _).vb

lemma qc_free : (R.free ι).QC := (R.freeOn_free ι _).qc

lemma generated_free : (R.free ι).Generated := (R.freeOn_free ι _).genOn.generatedOn

end RingSh
end OAI.NumberTheory.Transcendence

end
end
end
