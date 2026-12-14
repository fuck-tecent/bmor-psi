import Mathlib.Topology.Compactness.Paracompact
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part018Diagram
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part083GodExcision

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Soft
section

/-!
# Flabby and soft sheaves

* `Sheets.Flabby`, `Sheets.Soft`: sections over open (resp. closed)
  sets extend globally.
* `Sheets.On W s`: the family `s` gives a section of the restricted
  sheaf on `W` (iff continuous into the total space).
* Extension to a neighborhood for sections over closed sets in a
  paracompact Hausdorff space, or compact sets whose points can be
  separated in the ambient space.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

namespace Sheets

variable {A : X → Type*}

/-- All sections on `W` extend globally. -/
def Extends (a : TopSheets A) (W : Set X) : Prop :=
  ∀ ⦃s⦄, (a.onSet W).Global s → ∃ t, a.Global t ∧ ∀ x : W, t x = s x

/-- Flabby sheaf. -/
def Flabby (a : TopSheets A) : Prop :=
  ∀ ⦃W⦄, IsOpen W → a.Extends W

/-- Soft sheaf. -/
def Soft (a : TopSheets A) : Prop :=
  ∀ ⦃W⦄, IsClosed W → a.Extends W

/-- The family `s` gives a section on the subspace `W`. -/
def On (a : TopSheets A) (W : Set X) (s : ∀ x, A x) : Prop :=
  (a.onSet W).Global (fun x => s x)

variable {a : TopSheets A} {W W' : Set X} {s t : ∀ x, A x}

theorem RegOn.on (h : a.RegOn W s) : a.On W s := h.global_onSet

theorem Global.on (h : a.Global s) (W : Set X) : a.On W s := (h.regOn W).on

theorem on_iff_of_isOpen (h : IsOpen W) : a.On W s ↔ a.RegOn W s :=
  (regOn_iff_global_onSet h).symm

theorem On.regOn (h : a.On W s) (ho : IsOpen W) : a.RegOn W s :=
  (on_iff_of_isOpen ho).mp h

@[simp]
theorem on_univ : a.On univ s ↔ a.Global s :=
  (on_iff_of_isOpen isOpen_univ).trans regOn_univ

theorem on_iff_continuousOn :
    a.On W s ↔ ContinuousOn (fun x => (⟨x, s x⟩ : a.Total)) W := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact global_pull_iff_continuous (TopSite.val W)

theorem On.continuousOn (h : a.On W s) :
    ContinuousOn (fun x => (⟨x, s x⟩ : a.Total)) W :=
  on_iff_continuousOn.mp h

theorem On.mono (h : a.On W s) (hi : W' ⊆ W) : a.On W' s :=
  on_iff_continuousOn.mpr (h.continuousOn.mono hi)

theorem On.congr (h : a.On W s) (he : ∀ x ∈ W, s x = t x) : a.On W t :=
  on_iff_continuousOn.mpr (h.continuousOn.congr fun x hx => congrArg _ (he x hx).symm)

theorem on_empty : a.On ∅ s :=
  on_iff_continuousOn.mpr (continuousOn_empty _)

theorem On.eventuallyEq {x : X} (hs : a.On W s) (ht : a.On W t)
    (hx : x ∈ W) (e : s x = t x) : ∀ᶠ y in 𝓝[W] x, s y = t y := by
  rw [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact (Global.regAt hs ⟨x, hx⟩).eventuallyEq (Global.regAt ht ⟨x, hx⟩) e

theorem on_iff_local :
    a.On W s ↔ ∀ x ∈ W, ∃ t, a.RegAt x t ∧ ∀ᶠ y in 𝓝[W] x, t y = s y := by
  let : ∀ x, Nonempty (A x) := fun x => ⟨s x⟩
  rw [On, global_iff_regAt, Subtype.forall]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  simp only [nhdsWithin_eq_map_subtype_coe hx, eventually_map]
  exact regAt_pull_iff (f := TopSite.val W)

theorem Extends.on (h : a.Extends W) (hs : a.On W s) :
    ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x := by
  obtain ⟨t, ht, he⟩ := h hs
  exact ⟨t, ht, fun x hx => he ⟨x, hx⟩⟩

theorem Extends.regOn (h : a.Extends W) (hs : a.RegOn W s) :
    ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x :=
  h.on hs.on

section

variable [∀ x, Nonempty (A x)]

theorem exists_on {s : ∀ x : W, A x} (hs : (a.onSet W).Global s) :
    ∃ t, a.On W t ∧ ∀ x : W, t x = s x := by
  classical
  let t (x : X) := if h : x ∈ W then s ⟨x, h⟩ else Classical.ofNonempty
  have he (x : W) : t x.val = s x := dite_eq_left x.property
  exact ⟨t, show (a.onSet W).Global _ from (funext he).symm ▸ hs, he⟩

theorem extends_of_on (h : ∀ s, a.On W s → ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x) :
    a.Extends W := by
  intro s hs
  obtain ⟨t, ht, he⟩ := exists_on hs
  obtain ⟨u, hu, hf⟩ := h t ht
  exact ⟨u, hu, fun x => (hf x x.property).trans (he x)⟩

theorem flabby_of_regOn
    (h : ∀ W, IsOpen W → ∀ s, a.RegOn W s → ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x) :
    a.Flabby :=
  fun W ho => extends_of_on fun s hs => h W ho s (hs.regOn ho)

end

theorem Flabby.extend_regOn (h : a.Flabby) (hs : a.RegOn W s) :
    ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x := by
  obtain ⟨t, ht, he⟩ := (h isOpen_regAt).regOn (s := s) fun _ hx => hx
  exact ⟨t, ht, fun x hx => he x (hs hx)⟩

section Map

variable {B : X → Type*} {D : X → Type*} {b : TopSheets B} {d : TopSheets D}

theorem Map.on {f : ∀ x, A x → B x} (hf : a.Map b f) (hs : a.On W s) :
    b.On W (fun x => f x (s x)) :=
  ((TopSite.subtype W).pull_map hf).global hs

theorem Map₂.on {f : ∀ x, A x → B x → D x} (hf : a.Map₂ b d f)
    (hs : a.On W s) {u : ∀ x, B x} (hu : b.On W u) :
    d.On W (fun x => f x (s x) (u x)) :=
  fun V => (TopSite.subtype W).pull_map₂ hf (hs V) (hu V)

theorem Extends.retract {i : ∀ x, A x → B x} {r : ∀ x, B x → A x}
    (h : b.Extends W) (hi : a.Map b i) (hr : b.Map a r)
    (he : ∀ x v, r x (i x v) = v) : a.Extends W := by
  intro s hs
  obtain ⟨t, ht, hf⟩ := h (((TopSite.subtype W).pull_map hi).global hs)
  exact ⟨_, hr.global ht, fun x => (congrArg (r x) (hf x)).trans (he _ _)⟩

end Map

section Add

variable [∀ x, AddCommGroup (A x)] [a.Additive]

theorem on_zero : a.On W 0 :=
  (global_zero a).on W

theorem On.add (hs : a.On W s) (ht : a.On W t) : a.On W (s + t) :=
  (Additive.add (a := a) ).on hs ht

theorem On.neg (hs : a.On W s) : a.On W (-s) :=
  (Additive.neg (a := a) ).on hs

theorem On.sub (hs : a.On W s) (ht : a.On W t) : a.On W (s - t) := by
  rw [sub_eq_add_neg]; exact hs.add ht.neg

end Add

section Pull

variable (f : C(Y, X)) {V : Set Y}

theorem on_pull_iff {s : ∀ y, A (f y)} :
    ((TopSite.map f).pullSheets a).On V s ↔
      ContinuousOn (fun y => (⟨f y, s y⟩ : a.Total)) V := by
  rw [on_iff_continuousOn]
  rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict,
    Total.continuous_pull_iff]
  exact ⟨fun h => h.2, fun h => ⟨continuous_subtype_val, h⟩⟩

theorem On.pull (hs : a.On W s) (h : MapsTo f V W) :
    ((TopSite.map f).pullSheets a).On V (fun y => s (f y)) :=
  (on_pull_iff f).mpr (hs.continuousOn.comp f.continuous.continuousOn h)

theorem on_image_iff (hf : IsInducing f) :
    a.On (f '' V) s ↔ ((TopSite.map f).pullSheets a).On V (fun y => s (f y)) :=
  on_iff_continuousOn.trans (hf.continuousOn_image_iff.trans (on_pull_iff f).symm)

theorem exists_on_image [∀ x, Nonempty (A x)] (hf : IsEmbedding f)
    {s : ∀ y, A (f y)} (hs : ((TopSite.map f).pullSheets a).On V s) :
    ∃ t, a.On (f '' V) t ∧ ∀ y, t (f y) = s y := by
  have (x : X) : ∃ v : A x, ∀ y (e : x = f y), (e ▸ v : A (f y)) = s y := by
    by_cases h : x ∈ range f
    · obtain ⟨y, rfl⟩ := h
      refine ⟨s y, fun z e => ?_⟩
      obtain rfl := hf.injective e
      rfl
    · exact ⟨Classical.ofNonempty, fun y e => (h ⟨y, e.symm⟩).elim⟩
  choose t ht using this
  have e : ∀ y, t (f y) = s y := fun y => ht _ y rfl
  exact ⟨t, (on_image_iff f hf.isInducing).mpr ((funext e).symm ▸ hs), e⟩

theorem Extends.pull [∀ x, Nonempty (A x)] (h : a.Extends (f '' V))
    (hf : IsEmbedding f) : ((TopSite.map f).pullSheets a).Extends V := by
  refine extends_of_on fun s hs => ?_
  obtain ⟨t, ht, he⟩ := exists_on_image f hf hs
  obtain ⟨u, hu, he'⟩ := h.on ht
  exact ⟨_, (TopSite.map f).pull_global hu,
    fun y hy => (he' _ ⟨y, hy, rfl⟩).trans (he y)⟩

theorem Flabby.pull [∀ x, Nonempty (A x)] (h : a.Flabby)
    (hf : IsOpenEmbedding f) : ((TopSite.map f).pullSheets a).Flabby :=
  fun _ ho => (h (hf.isOpenMap _ ho)).pull f hf.isEmbedding

theorem Soft.pull [∀ x, Nonempty (A x)] (h : a.Soft)
    (hf : IsClosedEmbedding f) : ((TopSite.map f).pullSheets a).Soft :=
  fun _ hc => (h (hf.isClosedMap _ hc)).pull f hf.isEmbedding

end Pull

end Sheets

namespace TopSite

/-- Closed, locally finite shrinking for neighborhoods along a subset. -/
def Shrinkable (W : Set X) : Prop :=
  ∀ u : W → Set X, (∀ x : W, u x ∈ 𝓝 x.val) →
    ∃ v : W → Set X, (∀ i, IsClosed (v i)) ∧ LocallyFinite v ∧
      W ⊆ ⋃ i, interior (v i) ∧ ∀ i, v i ∩ W ⊆ u i

theorem shrinkable_closed [ParacompactSpace X] [RegularSpace X]
    {W : Set X} (h : IsClosed W) : Shrinkable W := by
  intro u hu
  choose t ht hc hs using fun i => exists_mem_nhds_isClosed_subset (hu i)
  obtain ⟨v, hv, hcov, hlf, hvt⟩ := precise_refinement_set h
    (fun i => interior (t i)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (ht ⟨x, hx⟩)⟩)
  refine ⟨fun i => closure (v i), fun _ => isClosed_closure, hlf.closure,
    hcov.trans (iUnion_mono fun i => interior_maximal subset_closure (hv i)), fun i => ?_⟩
  exact inter_subset_left.trans
    ((closure_minimal ((hvt i).trans interior_subset) (hc i)).trans (hs i))

private theorem ambient_shrink {W : Set X} (h : IsCompact W)
    (hd : W.PairwiseDisjoint 𝓝) {x : X} (hx : x ∈ W) {u : Set X} (hu : u ∈ 𝓝 x) :
    ∃ t ∈ 𝓝 x, IsClosed t ∧ t ∩ W ⊆ u := by
  obtain ⟨u', hsub, ho, hx'⟩ := mem_nhds_iff.mp hu
  suffices ∃ t ∈ 𝓝 x, IsClosed t ∧ Disjoint t (W \ u') by
    obtain ⟨t, hx, hc, hd⟩ := this
    exact ⟨t, hx, hc, fun _ hy => hsub (by_contra fun hn =>
      Set.disjoint_left.mp hd hy.1 ⟨hy.2, hn⟩)⟩
  apply (h.diff ho).induction_on (p := fun s => ∃ t ∈ 𝓝 x, IsClosed t ∧ Disjoint t s)
  · exact ⟨univ, univ_mem, isClosed_univ, disjoint_empty _⟩
  · rintro _ _ hs ⟨t, ht, hc, hd⟩
    exact ⟨t, ht, hc, hd.mono_right hs⟩
  · rintro _ _ ⟨t, ht, hc, hd⟩ ⟨t', ht', hc', hd'⟩
    exact ⟨_, inter_mem ht ht', hc.inter hc', disjoint_union_right.mpr
      ⟨hd.mono_left inter_subset_left, hd'.mono_left inter_subset_right⟩⟩
  · intro y hy
    obtain ⟨s, hs, v, hv, hd⟩ :=
      Filter.disjoint_iff.mp (hd hx hy.1 (fun e => hy.2 (e ▸ hx')))
    obtain ⟨v', hvv, ho, hy'⟩ := mem_nhds_iff.mp hv
    exact ⟨v', mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy'), v'ᶜ,
      mem_of_superset hs (fun _ h1 h2 => Set.disjoint_left.mp hd h1 (hvv h2)),
      ho.isClosed_compl, disjoint_compl_left⟩

theorem shrinkable_compact {W : Set X} (h : IsCompact W)
    (hd : W.PairwiseDisjoint 𝓝) : Shrinkable W := by
  classical
  intro u hu
  choose t ht hc hs using fun i => ambient_shrink h hd i.property (hu i)
  obtain ⟨I, hI⟩ := h.elim_finite_subcover (fun i => interior (t i))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr
      ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (ht ⟨x, hx⟩)⟩)
  let v (i : W) := if i ∈ I then t i else ∅
  refine ⟨v, fun i => ?_, fun x => ?_, ?_, fun i => ?_⟩
  · dsimp [v]
    split
    · exact hc i
    · exact isClosed_empty
  · refine ⟨univ, univ_mem, I.finite_toSet.subset ?_⟩
    rintro i ⟨y, hy, -⟩
    by_contra hn
    simp [v, show i ∉ I from hn] at hy
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨i, by simpa [v, hi] using hxi⟩
  · dsimp [v]
    split
    · exact hs i
    · simp

end TopSite

namespace Sheets

variable {A : X → Type*} {a : TopSheets A} {W : Set X} {s : ∀ x, A x}

/-- Extend a section over a shrinkable subset to a neighborhood. -/
theorem On.exists_regOn (hs : a.On W s) (hw : TopSite.Shrinkable W) :
    ∃ t, a.RegOn W t ∧ ∀ x ∈ W, t x = s x := by
  classical
  choose u hu he using fun x : W => on_iff_local.mp hs x x.property
  obtain ⟨v, hc, hf, hcov, hv⟩ :=
    hw (fun i => {x | x ∈ W → a.RegAt x (u i) ∧ u i x = s x}) (fun i => by
      have he' : ∀ᶠ x in 𝓝 i.val, x ∈ W → u i x = s x := eventually_nhdsWithin_iff.mp (he i)
      exact ((hu i).eventually.and he').mono fun _ h hx => ⟨h.1, h.2 hx⟩)
  let t x := if h : ∃ i, x ∈ v i then u h.choose x else s x
  refine ⟨t, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨hreg, he⟩ := hv i ⟨interior_subset hi, hx⟩ hx
    have he' : ∀ᶠ y in 𝓝 x, ∀ j ∈ {k | x ∈ v k}, u i y = u j y := by
      refine (hf.point_finite x).eventually_all.mpr fun j hj => ?_
      obtain ⟨hreg', he'⟩ := hv j ⟨hj, hx⟩ hx
      exact hreg.eventuallyEq hreg' (he.trans he'.symm)
    apply hreg.congr
    filter_upwards [he', hf.eventually_subset hc x, mem_interior_iff_mem_nhds.mp hi]
      with y heq hsub hy
    have h : ∃ j, y ∈ v j := ⟨i, hy⟩
    dsimp [t]
    rw [dite_eq_left h]
    exact (heq _ (hsub h.choose_spec))
  · dsimp [t]
    split
    next h => exact (hv h.choose ⟨h.choose_spec, hx⟩ hx).2
    rfl

variable [∀ x, Nonempty (A x)]

theorem extends_of_regOn (hw : TopSite.Shrinkable W)
    (h : ∀ s, a.RegOn W s → ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x) :
    a.Extends W := by
  refine extends_of_on fun s hs => ?_
  obtain ⟨t, ht, he⟩ := hs.exists_regOn hw
  obtain ⟨u, hu, he'⟩ := h t ht
  exact ⟨u, hu, fun x hx => (he' x hx).trans (he x hx)⟩

theorem soft_of_regOn [ParacompactSpace X] [RegularSpace X]
    (h : ∀ W, IsClosed W → ∀ s, a.RegOn W s → ∃ t, a.Global t ∧ ∀ x ∈ W, t x = s x) :
    a.Soft :=
  fun W hw => extends_of_regOn (TopSite.shrinkable_closed hw) (h W hw)

theorem Flabby.soft [ParacompactSpace X] [RegularSpace X] (h : a.Flabby) : a.Soft :=
  soft_of_regOn fun _ _ _ => h.extend_regOn

theorem Flabby.extends_compact (h : a.Flabby) (hc : IsCompact W)
    (hd : W.PairwiseDisjoint 𝓝) : a.Extends W :=
  extends_of_regOn (TopSite.shrinkable_compact hc hd) fun _ => h.extend_regOn

theorem Flabby.pull_soft [CompactSpace Y] (h : a.Flabby)
    (f : C(Y, X)) (hf : IsEmbedding f) (hd : (range f).PairwiseDisjoint 𝓝) :
    ((TopSite.map f).pullSheets a).Soft :=
  fun _ hc => (h.extends_compact (hc.isCompact.image f.continuous)
      (hd.subset (image_subset_range _ _))).pull f hf

end Sheets

namespace TopSite

/-- Two patching modes for extension arguments. -/
inductive Patches : (Set X → Prop) → Prop
  | opens : Patches IsOpen
  | closed [ParacompactSpace X] [RegularSpace X] : Patches IsClosed

variable {P : Set X → Prop}

theorem Patches.univ (hp : Patches P) : P Set.univ := by
  cases hp
  · exact isOpen_univ
  · exact isClosed_univ

theorem Patches.inter (hp : Patches P) {U V : Set X} (hu : P U) (hv : P V) :
    P (U ∩ V) := by
  cases hp <;> exact hu.inter hv

open Sheets

variable {A : X → Type*} {a : TopSheets A} {W : Set X}

/-- Refine an open cover by patches for which arbitrary subunions
are admissible and have the final topology. -/
theorem Patches.refine (hp : Patches P) (hw : P W)
    (a : TopSheets A) (u : W → Set X) (hu : ∀ i : W, u i ∈ 𝓝 i.val) :
    ∃ v : W → Set X,
      (∀ i, P (v i)) ∧
      (∀ i, v i ⊆ u i ∩ W) ∧
      W ⊆ ⋃ i, v i ∧
      ∀ I : Set W, P (⋃ i : I, v i.val) ∧
        ∀ s, (∀ i ∈ I, a.On (v i) s) → a.On (⋃ i : I, v i.val) s := by
  cases hp
  case opens =>
    let v i := interior (u i) ∩ W
    have hv i : IsOpen (v i) := isOpen_interior.inter hw
    refine ⟨v, hv, fun _ => inter_subset_inter_left _ interior_subset, ?_, fun I => ?_⟩
    · exact fun x hx => mem_iUnion.mpr
        ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hu ⟨x, hx⟩), hx⟩
    · refine ⟨isOpen_iUnion fun _ => hv _, fun s hs => RegOn.on fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact (hs i i.property).regOn (hv _) hi
  case closed =>
    obtain ⟨v, hv, hf, hcov, hs⟩ := shrinkable_closed hw u hu
    let p i := v i ∩ W
    have hc i : IsClosed (p i) := (hv i).inter hw
    refine ⟨p, hc, fun i => subset_inter (hs i) inter_subset_right, ?_, fun I => ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨i, interior_subset hi, hx⟩
    · have hf' : LocallyFinite p := hf.subset fun _ => inter_subset_left
      have hf'' : LocallyFinite (fun i : I => p i.val) := hf'.comp_injective Subtype.val_injective
      exact ⟨hf''.isClosed_iUnion (fun _ => hc _), fun s hs => on_iff_continuousOn.mpr
        (hf''.continuousOn_iUnion (fun _ => hc _) fun i => (hs i i.property).continuousOn)⟩

/-- Solve a condition by patching. The step is: given solutions over
admissible `U` and `V`, adjust the second to agree on the overlap. -/
theorem Patches.solve [∀ x, Nonempty (A x)]
    (hp : Patches P) (hw : P W) (R : ∀ x, A x → Prop)
    (hl : ∀ x ∈ W, ∃ u ∈ 𝓝 x, ∃ s, a.On (u ∩ W) s ∧ ∀ y ∈ u ∩ W, R y (s y))
    (hstep : ∀ ⦃U V⦄, U ⊆ W → V ⊆ W → P U → P V →
      ∀ ⦃s t⦄, a.On U s → a.On V t → (∀ x ∈ U, R x (s x)) → (∀ x ∈ V, R x (t x)) →
        ∃ t', a.On V t' ∧ (∀ x ∈ V, R x (t' x)) ∧ ∀ x ∈ U ∩ V, s x = t' x) :
    ∃ s, a.On W s ∧ ∀ x ∈ W, R x (s x) := by
  classical
  choose u hu t ht ht' using fun x : W => hl x x.property
  obtain ⟨v, hv, hvu, hcov, hglue⟩ := hp.refine hw a u hu
  have hvw i : v i ⊆ W := (hvu i).trans inter_subset_right
  -- Maximal compatible family of local solutions.
  let L := (i : W) × {s // a.On (v i) s ∧ ∀ x ∈ v i, R x (s x)}
  let r (p q : L) := ∀ x ∈ v p.1, x ∈ v q.1 → p.2.val x = q.2.val x
  let : Std.Refl r := ⟨fun _ _ _ _ => rfl⟩
  obtain ⟨M, hm, -⟩ := (IsChain.empty (r := r)).exists_maxChain
  let I : Set W := Sigma.fst '' M
  let U := ⋃ i : I, v i.val
  have sub {p} (hp : p ∈ M) : v p.1 ⊆ U :=
    subset_iUnion (fun i : I => v i.val) (⟨_, p, hp, rfl⟩ : I)
  -- Glue it.
  have point x : ∃ z : A x, (x ∈ U → R x z) ∧ ∀ p ∈ M, x ∈ v p.1 → p.2.val x = z := by
    by_cases hx : x ∈ U
    · obtain ⟨⟨_, p, hp, rfl⟩, hxp⟩ := mem_iUnion.mp hx
      refine ⟨_, fun _ => p.2.property.2 x hxp, fun q hq hxq => ?_⟩
      rcases hm.1.total hq hp with e | e
      · exact e x hxq hxp
      · exact (e x hxp hxq).symm
    · exact ⟨Classical.ofNonempty, fun h => (hx h).elim,
        fun p hp h => (hx (sub hp h)).elim⟩
  choose s hs he using point
  have hon : a.On U s := by
    apply (hglue I).2
    rintro _ ⟨p, hp, rfl⟩
    exact p.2.property.1.congr fun x => he x p hp
  -- The family must cover everything by the adjustment assumption.
  have hWU : W ⊆ U := by
    refine hcov.trans (iUnion_subset fun i => ?_)
    have hU : U ⊆ W := iUnion_subset fun _ => hvw _
    obtain ⟨z, hz, hz', hez⟩ := hstep hU (hvw i) (hglue I).1 (hv i)
      hon ((ht i).mono (hvu i)) hs (fun x hx => ht' i x (hvu i hx))
    let p : L := ⟨i, z, hz, hz'⟩
    have hp : p ∈ M := by
      have hnew : IsChain r (insert p M) :=
        hm.1.insert fun q hq _ => .inr fun x hxq hxp =>
          (he x q hq hxq).trans (hez x ⟨sub hq hxq, hxp⟩)
      rw [hm.2 hnew (subset_insert ..)]
      exact mem_insert _ _
    exact sub hp
  exact ⟨s, hon.mono hWU, fun x hx => hs x (hWU hx)⟩

end TopSite

namespace Sheets

section Additive

variable {A : X → Type*} {B : X → Type*} {D : X → Type*}
variable [∀ x, AddCommGroup (A x)] [∀ x, AddCommGroup (B x)] [∀ x, AddCommGroup (D x)]
variable {P : Set X → Prop} {a : TopSheets A} {b : TopSheets B}
  {f : ∀ x, A x →+ B x} {g : ∀ x, B x →+ D x}

/-- Extension property for a kernel, on admissible sets `P`. -/
def KerExtends (a : TopSheets A) (P : Set X → Prop) (f : ∀ x, A x →+ B x) : Prop :=
  ∀ ⦃W⦄, P W → ∀ ⦃s⦄, a.On W s → (∀ x ∈ W, f x (s x) = 0) →
    ∃ t, a.Global t ∧ (∀ x, f x (t x) = 0) ∧ (∀ x ∈ W, t x = s x)

variable [a.Additive]

theorem kerExtends_of_injective (h : ∀ x, Function.Injective (f x)) :
    a.KerExtends P f :=
  fun _ _ _ _ hs => ⟨0, global_zero a, fun x => map_zero (f x),
    fun x hx => h x ((map_zero (f x)).trans (hs x hx).symm)⟩

/-- Lift a section if the kernel has the extension property. -/
theorem KerExtends.lift (h : a.KerExtends P f) (hp : TopSite.Patches P)
    (hf : a.Map b (fun x => f x))
    {W} (hw : P W) {s} (hs : b.On W s) (hex : ∀ x ∈ W, s x ∈ range (f x)) :
    ∃ t, a.On W t ∧ ∀ x ∈ W, f x (t x) = s x := by
  refine hp.solve hw (fun x z => f x z = s x) ?_ ?_
  · intro x hx
    obtain ⟨s', hs', he⟩ := on_iff_local.mp hs x hx
    obtain ⟨v, hv⟩ := hex x hx
    have e : f x v = s' x := hv.trans (he.self_of_nhdsWithin hx).symm
    obtain ⟨t, ht, -, he'⟩ := hf.exists_lift_regAt hs' v e
    obtain ⟨u, hu, hu'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (he.and (he'.and ht.eventually |>.filter_mono nhdsWithin_le_nhds))
    exact ⟨u, hu, t, RegOn.on (fun y hy => (hu' hy).2.2),
      fun y hy => (hu' hy).2.1.trans (hu' hy).1⟩
  · intro U V _ _ hu hv t t' ht ht' he he'
    obtain ⟨z, hz, hzero, hze⟩ := h (hp.inter hu hv)
      ((ht.mono inter_subset_left).sub (ht'.mono inter_subset_right)) (by
        intro x hx
        rw [Pi.sub_apply, map_sub, he x hx.1, he' x hx.2, sub_self])
    refine ⟨z + t', (hz.on _).add ht', fun x hx => ?_, fun x hx => ?_⟩
    · rw [Pi.add_apply, map_add, hzero, he' x hx, zero_add]
    · rw [Pi.add_apply, hze x hx, Pi.sub_apply, sub_add_cancel]

theorem KerExtends.lift_global (h : a.KerExtends P f) (hp : TopSite.Patches P)
    (hf : a.Map b (fun x => f x))
    {s} (hs : b.Global s) (hex : ∀ x, s x ∈ range (f x)) :
    ∃ t, a.Global t ∧ ∀ x, f x (t x) = s x := by
  obtain ⟨t, ht, he⟩ := h.lift hp hf hp.univ (hs.on _) (fun x _ => hex x)
  exact ⟨t, on_univ.mp ht, fun x => he x trivial⟩

/-- Inductive step for an exact complex: if the term and its subsheaf
of cycles have the extension property, so do the next cycles. -/
theorem KerExtends.next (h : a.KerExtends P f) (hp : TopSite.Patches P)
    (hf : a.Map b (fun x => f x))
    (ha : ∀ W, P W → a.Extends W)
    (hex : ∀ x y, g x y = 0 ↔ y ∈ range (f x)) : b.KerExtends P g := by
  intro W hw s hs hs0
  obtain ⟨t, ht, he⟩ := h.lift hp hf hw hs (fun x hx => (hex x _).mp (hs0 x hx))
  obtain ⟨u, hu, hue⟩ := (ha W hw).on ht
  exact ⟨_, hf.global hu, fun x => (hex x _).mpr ⟨_, rfl⟩,
    fun x hx => (congrArg (f x) (hue x hx)).trans (he x hx)⟩

end Additive

/-- Cutoff endomorphism criterion. -/
theorem soft_of_cutoff [ParacompactSpace X] [T2Space X]
    {A : X → Type*} [∀ x, AddCommGroup (A x)] {a : TopSheets A} [a.Additive]
    (h : ∀ K L : Set X, IsClosed K → IsClosed L → Disjoint K L →
      ∃ f, a.Map a f ∧ (∀ x ∈ K, ∀ v, f x v = v) ∧ (∀ x ∈ L, ∀ v, f x v = 0)) :
    a.Soft := by
  refine soft_of_regOn fun K hk s hs => ?_
  have hk' : K ⊆ {x | a.RegAt x s} := fun _ hx => hs hx
  obtain ⟨u, hu, hku, hu'⟩ := normal_exists_closure_subset hk isOpen_regAt hk'
  obtain ⟨f, hf, he, hz⟩ := h K uᶜ hk hu.isClosed_compl
    (disjoint_compl_right.mono_left hku)
  refine ⟨fun x => f x (s x), global_of_regAt fun x => ?_, fun x hx => he x hx _⟩
  by_cases hx : x ∈ closure u
  · exact hf.regAt (hu' hx)
  · refine (a.regAt_zero x).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact (hz y (fun hy' => hy (subset_closure hy')) _).symm

end Sheets

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
section

/-!
# Acyclicity of flabby or soft sheaves

If a bounded below complex has flabby terms (or soft terms in the
paracompact Hausdorff case), then global sections has no cohomology
below the lowest stalkwise cohomological degree, and at that degree
one can compute its cohomology as global sections of the cohomology
sheaf. In particular global sections preserves acyclicity. Applying
this to a fiber, global sections preserves quasi-isomorphisms too.

We also check flabbiness of the terms in the Godement resolution.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopSite Set

variable {X : Type} [TopologicalSpace X] {P : Set X → Prop}

namespace CxSh

def Patchable (A : CxSh (TopSite X)) (P : Set X → Prop) : Prop :=
  ∀ i ⦃W⦄, P W → (A.sheets i).Extends W

/-- Each term is flabby. -/
abbrev Flabby (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Flabby

/-- Each term is soft. -/
abbrev Soft (A : CxSh (TopSite X)) : Prop :=
  ∀ i, (A.sheets i).Soft

abbrev gEval {S : Site} (A : CxSh S) (p : S.pt) : (OAI.NumberTheory.Transcendence.Cx.Hom (A.globalCx) (A.stalk p)) :=
  A.sectionEval (Sh.const S Unit) p ()

theorem global_gEval {S : Site} {A : CxSh S} {i} (s : A.globalCx.E i) :
    (A.sheets i).Global (fun p => (A.gEval p).f i s) :=
  Sheets.Hom.isGlobal s

variable {A : CxSh (TopSite X)} {i j : ℤ}

theorem Flabby.patchable (h : A.Flabby) : A.Patchable IsOpen := h

theorem Soft.patchable (h : A.Soft) : A.Patchable IsClosed := h

theorem Flabby.soft [ParacompactSpace X] [RegularSpace X] (h : A.Flabby) :
    A.Soft := fun i => (h i).soft

open Sheets Topology

namespace Patchable

section Low

variable (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
  (hl : ∀ (x : X) k, k < i → Subsingleton ((A.stalk x).H k))

include hp ha hb hl

theorem kerExtends {k : ℤ} (e : k+1=j) (hk : k < i) :
    (A.sheets k).KerExtends P (fun x => (A.stalk x).d e) := by
  subst j
  obtain ⟨b, hb⟩ := hb
  by_cases hk' : b - 1 ≤ k
  · induction k, hk' using Int.leInduction with
    | base =>
      exact kerExtends_of_injective fun x _ _ _ => (hb x _ (by omega)).elim _ _
    | succ k hk' ih =>
      refine (ih (by omega)).next hp (A.d_map rfl) (fun _ h => ha k h) (fun x s => ?_)
      constructor
      · intro hs
        exact (Cx.exact_iff.mp (hl x _ hk) s hs).exists_d_eq rfl
      · rintro ⟨t, rfl⟩
        exact Cx.d_d ..
  · exact kerExtends_of_injective fun x _ _ _ => (hb x _ (by omega)).elim _ _

/-- A boundary section over an admissible set is bounded there by
the restriction of a global cochain. -/
theorem primitive (e : j+1=i) {W} (hw : P W) {s}
    (hs : (A.sheets i).On W s) (hd : ∀ x ∈ W, (A.stalk x).Bdry (s x)) :
    ∃ t, (A.sheets j).Global t ∧ ∀ x ∈ W, (A.stalk x).d e (t x) = s x := by
  obtain ⟨t, ht, ht'⟩ := (ha.kerExtends hp hb hl e (by omega)).lift hp
    (A.d_map e) hw hs (fun x hx => (hd x hx).exists_d_eq e)
  obtain ⟨u, hu, he⟩ := (ha j hw).on ht
  exact ⟨u, hu, fun x hx => by rw [he x hx]; exact ht' x hx⟩

theorem global_H_ext {a b : A.globalCx.H i}
    (he : ∀ x, (A.gEval x).H i a = (A.gEval x).H i b) : a = b := by
  rw [← sub_eq_zero]
  obtain ⟨s, hs, hcl⟩ := Cx.cl_surj (a - b)
  obtain ⟨t, ht, ht'⟩ := ha.primitive hp hb hl (sub_add_cancel i 1) hp.univ
    ((global_gEval s).on _) (by
      intro x _
      rw [← Cx.cl_eq_zero (hs.map _), ← Cx.Hom.H_cl _ hs, hcl, map_sub, he, sub_self])
  rw [← hcl, Cx.cl_eq_zero hs]
  exact ⟨mkGlobal _ t ht, section_ext fun x _ => ht' x trivial⟩

theorem global_H_exists (c : ∀ x : X, (A.stalk x).H i)
    (h : ∀ x, ∃ W ∈ 𝓝 x, ∃ s, (A.sheets i).On W s ∧
      ∀ y ∈ W, (A.stalk y).Cycle (s y) ∧ (A.stalk y).cl (s y) = c y) :
    ∃ a, ∀ x, (A.gEval x).H i a = c x := by
  let R (x : X) (v : (A.stalk x).E i) := (A.stalk x).Cycle v ∧ (A.stalk x).cl v = c x
  suffices ∃ s, (A.sheets i).On univ s ∧ ∀ x ∈ univ, R x (s x) by
    obtain ⟨s, hs, hs'⟩ := this
    let t : A.globalCx.E i := mkGlobal _ s (on_univ.mp hs)
    have ht : A.globalCx.Cycle t := section_ext fun x _ => (hs' x trivial).1
    exact ⟨A.globalCx.cl t, fun x => by rw [Cx.Hom.H_cl _ ht]; exact (hs' x trivial).2⟩
  refine hp.solve hp.univ R ?_ ?_
  · simpa only [mem_univ, inter_univ, true_implies] using h
  · intro U V _ _ hu hv s t hs ht hs' ht'
    obtain ⟨z, hz, he⟩ := ha.primitive hp hb hl (sub_add_cancel i 1) (hp.inter hu hv)
      ((hs.mono inter_subset_left).sub (ht.mono inter_subset_right)) (by
        intro x hx
        rw [Pi.sub_apply, ← Cx.cl_eq_cl (hs' x hx.1).1 (ht' x hx.2).1,
          (hs' x hx.1).2, (ht' x hx.2).2])
    refine ⟨_, (((A.d_map (sub_add_cancel i 1)).global hz).on V).add ht, fun x hx => ?_, fun x hx => ?_⟩
    · rw [Pi.add_apply]
      have hd := Cx.bdry_d (sub_add_cancel i 1) (z x)
      refine ⟨hd.cycle.add (ht' x hx).1, ?_⟩
      rw [Cx.cl_add hd.cycle (ht' x hx).1, (Cx.cl_eq_zero hd.cycle).mpr hd,
        zero_add, (ht' x hx).2]
    · rw [Pi.add_apply, he x hx, Pi.sub_apply, sub_add_cancel]

end Low

theorem global_H_trivial (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
    (h : ∀ (x : X) k, k ≤ i → Subsingleton ((A.stalk x).H k)) :
    Subsingleton (A.globalCx.H i) :=
  ⟨fun _ _ => ha.global_H_ext hp hb (fun x k hk => h x k hk.le)
    (fun x => (h x i le_rfl).elim _ _)⟩

theorem global_acyclic (hp : Patches P) (ha : A.Patchable P) (hb : A.BoundedBelow)
    (h : ∀ x, (A.stalk x).Acyclic) :
    A.globalCx.Acyclic :=
  fun _ => ha.global_H_trivial hp hb (fun x k _ => h x k)

end Patchable

end CxSh

namespace Sheets

variable {A : X → Type*} {B : X → Type*}
  {a : TopSheets A} {b : TopSheets B} {W : Set X}

theorem Extends.prod (ha : a.Extends W) (hb : b.Extends W) :
    (a.prod b).Extends W := by
  intro s hs
  obtain ⟨t, ht, ht'⟩ := ha (((TopSite.subtype W).pull_map (map_fst a b)).global hs)
  obtain ⟨u, hu, hu'⟩ := hb (((TopSite.subtype W).pull_map (map_snd a b)).global hs)
  exact ⟨fun x => (t x, u x), fun V => (ht V).pair (hu V),
    fun x => Prod.ext (ht' x) (hu' x)⟩

end Sheets

namespace CxSh

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X)}

theorem Patchable.fiber (ha : A.Patchable P) (hb : B.Patchable P) (u : A.Hom B) :
    (fiber u).Patchable P :=
  fun i _ hw => (ha i hw).prod (hb _ hw)

abbrev Hom.onGlobal {S : Site} {A : CxSh S} {B : CxSh S} (u : A.Hom B) :
    (OAI.NumberTheory.Transcendence.Cx.Hom (A.globalCx) (B.globalCx)) :=
  u.onSection _

theorem Patchable.global_qiso (hp : Patches P)
    (ha : A.Patchable P) (hb : B.Patchable P)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) :
    u.onGlobal.Qiso :=
  fiber.acyclic_section_iff.mp ((ha.fiber hb u).global_acyclic hp (ha'.fiber hb')
    fun p => Cx.fiber.acyclic_iff.mpr (h p))

/-! ### Extension for Godement terms -/

open Function

variable {S : Site} {U : Sh S} {V : Sh S}

theorem res_coind_surj (F : S.pt → Cx) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((coind F).res f).f i) := by
  intro s
  choose t ht using fun p => (hf p).surjective_comp_right
    (fun x => (extractEval F U p x).f i s)
  obtain ⟨u, hu⟩ := (extractEval_bijective F V i).2 t
  exact ⟨u, extractEval_ext _ fun p x =>
    (congrFun (congrFun hu p) (f p x)).trans (congrFun (ht p) x)⟩

theorem res_step_surj (A : CxSh S) (n) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective (((A.step n).res f).f i) := by
  cases n with
  | zero => exact res_coind_surj A.stalk f hf i
  | succ n => exact res_coind_surj (A.step n).stalk f hf i

theorem res_god_surj (A : CxSh S) (f : U.Hom V)
    (hf : ∀ p, Injective (f p)) (i) :
    Surjective ((A.god.res f).f i) := by
  intro s
  have h : Surjective ((A.cosimp.res f).tot.f i) :=
    Cx.Tower.Hom.surjective_tot _ _ (fun n => A.res_step_surj n f hf _)
  obtain ⟨t, ht⟩ := h ((A.cochainUnpack U).f i s)
  obtain ⟨u, rfl⟩ := (A.cochainUnpack_bijective V i).2 t
  exact ⟨u, (A.cochainUnpack_bijective U i).1
    ((congrArg (fun g => g.f i u) (A.cochainUnpack_res f)).trans ht)⟩

end CxSh

namespace Sheets

variable {A : X → Type*} {a : TopSheets A}
  [∀ x, Nonempty (A x)]

theorem Flabby.global_hom (h : a.Flabby)
    {B : X → Type*} {b : TopSheets B} (hb : ∀ x, Subsingleton (B x)) (s : b.Hom a) :
    ∃ t, a.Global t ∧ ∀ x v, t x = s x v := by
  have (x : X) : ∃ z, ∀ v, z = s x v := by
    by_cases hx : Nonempty (B x)
    · exact ⟨s x hx.some, fun _ => congrArg _ ((hb x).elim _ _)⟩
    · exact ⟨Classical.ofNonempty, fun v => (hx ⟨v⟩).elim⟩
  choose t ht using this
  have he : a.RegOn {x | Nonempty (B x)} t := by
    rintro x ⟨v⟩
    obtain ⟨U, hx, u, hu, -⟩ := b.exists_good v
    exact ⟨U, hx.down, (s.map hu).congr fun y _ => (ht y _).symm⟩
  obtain ⟨g, hg, hg'⟩ := h.extend_regOn he
  exact ⟨g, hg, fun x v => (hg' x ⟨v⟩).trans (ht x v)⟩

theorem flabby_of_chart
    (h : ∀ (U : (TopSite X).Obj) (s : ((TopSite X).chart U).Hom a),
      ∃ t, a.Global t ∧ ∀ x v, t x = s x v) :
    a.Flabby := by
  refine flabby_of_regOn fun W ho s hs => ?_
  let U : (TopSite X).Obj := ⟨W, ho⟩
  obtain ⟨t, ht, he⟩ := h U ⟨_, (RegOn.good (U := U) hs).map⟩
  exact ⟨t, ht, fun x hx => he x ⟨hx⟩⟩

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : a.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushSheets a).Flabby := by
  obtain ⟨g, hg, -⟩ := (h isOpen_empty).on (on_empty (s := fun _ => Classical.ofNonempty))
  let : ∀ y, Nonempty (f.Push a y) := fun y => ⟨f.pushGlobal hg y ()⟩
  refine flabby_of_chart fun U s => ?_
  obtain ⟨t, ht, he⟩ := h.global_hom (fun _ => inferInstance)
    ((f.counit a).comp (f.pullHom s))
  refine ⟨_, (f.pushGlobal ht).isGlobal, ?_⟩
  let s' : ((TopSite Y).chart U).Hom (f.pushSheets a) :=
    ⟨fun y _ => f.pushGlobal ht y (), fun V _ _ => (f.pushGlobal ht).isGlobal V⟩
  have e : s' = s := f.push_ext fun x v => by
    refine Eq.trans ?_ (he x v)
    dsimp only [s', Geom.pushGlobal]
    rw [Geom.counit_transpose]
  exact fun y v => congrArg (fun s => s.app y v) e

theorem Flabby.eval_surj (h : a.Flabby) {x} (v : A x) :
    ∃ s, a.Global s ∧ s x = v := by
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt v
  have hs : a.RegOn {x} t := by rintro y rfl; exact ht
  obtain ⟨s, hs, he⟩ := h.extend_regOn hs
  exact ⟨s, hs, he x rfl⟩

theorem Soft.eval_surj [T1Space X] (h : a.Soft) {x} (v : A x) :
    ∃ s, a.Global s ∧ s x = v := by
  obtain ⟨t, ht, rfl⟩ := a.exists_regAt v
  have hs : a.RegOn {x} t := by rintro y rfl; exact ht
  obtain ⟨s, hs, he⟩ := (h isClosed_singleton).regOn hs
  exact ⟨s, hs, he x rfl⟩

end Sheets

namespace CxSh

open Function Sheets

theorem flabby_god (A : CxSh (TopSite X)) : A.god.Flabby := by
  intro i
  refine flabby_of_chart fun U s => ?_
  let m : ((TopSite X).yon U).Hom (Sh.const _ Unit) :=
    ⟨fun _ _ => (), fun V _ _ => Sheets.global_const _ () V⟩
  obtain ⟨t, ht⟩ := A.res_god_surj m (by rintro _ ⟨⟩ ⟨⟩ _; rfl) i s
  exact ⟨_, global_gEval t, fun x v => congrArg (fun s => s.app x v) ht⟩

theorem patchable_god (A : CxSh (TopSite X)) (h : Patches P) :
    A.god.Patchable P := by
  cases h
  · exact A.flabby_god.patchable
  · exact A.flabby_god.soft.patchable

variable {A : CxSh (TopSite X)}

theorem Flabby.push {Y : Type} [TopologicalSpace Y]
    (h : A.Flabby) (f : Geom (TopSite X) (TopSite Y)) :
    (f.pushCx A).Flabby :=
  fun i => (h i).push f

theorem Flabby.gEval_surjective (h : A.Flabby) (x) (i) :
    Surjective ((A.gEval x).f i) := by
  intro v
  obtain ⟨s, hs, he⟩ := (h i).eval_surj v
  exact ⟨mkGlobal _ s hs, he⟩

theorem Soft.gEval_surjective [T1Space X] (h : A.Soft) (x) (i) :
    Surjective ((A.gEval x).f i) := by
  intro v
  obtain ⟨s, hs, he⟩ := (h i).eval_surj v
  exact ⟨mkGlobal _ s hs, he⟩

variable {B : CxSh (TopSite X)}

theorem Flabby.global_qiso (ha : A.Flabby) (hb : B.Flabby)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) : u.onGlobal.Qiso :=
  ha.patchable.global_qiso .opens hb.patchable ha' hb' h

theorem Soft.global_qiso [ParacompactSpace X] [RegularSpace X]
    (ha : A.Soft) (hb : B.Soft)
    (ha' : A.BoundedBelow) (hb' : B.BoundedBelow)
    {u : A.Hom B} (h : u.Qiso) : u.onGlobal.Qiso :=
  ha.patchable.global_qiso .closed hb.patchable ha' hb' h

end CxSh

end OAI.NumberTheory.Transcendence

end
end
end
