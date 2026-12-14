import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part032Affine

abbrev FinitePi46 (α : Sort*) := Finite α

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
section

/-! # Ideal sheaves, stalks and effective Cartier divisors
Definitions complementing Mathlib's `IdealSheafData`.
-/

section
noncomputable section

namespace AlgebraicGeometry.Scheme

open scoped nonZeroDivisors

universe u

namespace IdealSheafData

variable {X : Scheme.{u}}

/-- The stalk of a quasi-coherent ideal. -/
def stalk (I : X.IdealSheafData) (x : X) : Ideal (X.Os x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.germOs U x hx)

/-- Ideal of finite type. -/
def FG (I : X.IdealSheafData) : Prop :=
  ∀ U, (I.ideal U).FG

/-- Condition that this ideal defines an effective Cartier divisor. -/
structure IsCartier (I : X.IdealSheafData) : Prop where
  fg : I.FG
  exists_stalk (x : X) : ∃ a ∈ (X.Os x)⁰, I.stalk x = Ideal.span {a}

end IdealSheafData

end AlgebraicGeometry.Scheme

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
section

/-! # Relative strict normal crossings

The divisor is encoded by a finite family of ideal sheaves. Labels may be
disconnected or empty; each individual closed subscheme must locally be
a coordinate divisor, and at any point all the labels whose supports meet
it must use distinct coordinates in a common system over the base.
-/

section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative strict normal crossings (including smoothness of `f`). -/
structure SNC (f : X ⟶ S) (D : ι → X.IdealSheafData) : Prop where
  finite : FinitePi46 ι
  smooth : Smooth f
  fg (i : ι) : (D i).FG
  coord (x : X) : ∃ z : {i // x ∈ (D i).support} → X.Os x,
    f.Coord x z ∧ ∀ i : {i // x ∈ (D i).support}, (D i).stalk x = Ideal.span {z i}

end AlgebraicGeometry.Scheme.Hom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Ideal.Basic
section

/-! # Stalks of ideal sheaves
* `Scheme.IdealSheafData.map_germOs_ideal`: on affine opens the stalk is
  obtained by extending the ideal of sections.
* `le_iff_stalk`: stalks detect inclusion of ideals (in particular equality).
* `ofStalk` constructor from locally presented stalks of ideals.
* Formula `stalk_comap` for stalks of pullbacks. Kernel formulas.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme

universe u
variable {X Y : Scheme.{u}}

namespace IdealSheafData

lemma exists_affine_nhds {x : X} {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧ ∀ y ∈ U.1, p y := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, h⟩ := X.isBasis_affineOpens.mem_nhds_iff.mp h
  exact ⟨⟨U, hU⟩, hx, fun _ hy ↦ h hy⟩

lemma exists_mem_affine (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨U, hx, -⟩ := exists_affine_nhds (x := x) (eventually_true _)
  exact ⟨U, hx⟩

section affineAux

lemma map_germOs_res {U V : X.Opens} (i : V ⟶ U) (J : Ideal Γ(X, U))
    (x : X) (hx : x ∈ V) :
    (J.map (X.presheaf.map i.op).hom).map (X.germOs V x hx) =
      J.map (X.germOs U x (i.le hx)) := by
  rw [Ideal.map_map, RingHom.ext (f := RingHom.comp _ _) (X.germOs_res i x hx)]

lemma ideal_ext {U : X.Opens} (hU : IsAffineOpen U) {J K : Ideal Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      J.map (X.germOs U x hx) = K.map (X.germOs U x hx)) : J = K :=
  hU.ideal_ext_iff.mpr h

lemma mem_ideal_of_germs {U : X.Opens} (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    {s : Γ(X, U)}
    (h : ∀ (x : X) (hx : x ∈ U),
      X.germOs U x hx s ∈ J.map (X.germOs U x hx)) : s ∈ J :=
  hU.mem_ideal_iff.mpr h

private lemma isLocalization_germ {U : X.Opens} (hU : IsAffineOpen U)
    (x : X) (hx : x ∈ U) :
    letI := (X.germOs U x hx).toAlgebra
    IsLocalization (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.Os x) :=
  hU.isLocalization_stalk ⟨x,hx⟩

end affineAux

section stalk

variable (I J : X.IdealSheafData) {U : X.affineOpens} {x : X}

@[simp]
lemma map_germOs_ideal (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    (I.ideal U).map (X.germOs U x hx) = I.stalk x := by
  unfold stalk
  refine le_antisymm (le_iSup₂_of_le U hx le_rfl)
    (iSup₂_le fun V hx' ↦ ?_)
  obtain ⟨W, hx'', h⟩ := exists_affine_nhds
    ((U.1.isOpen.eventually_mem hx).and (V.1.isOpen.eventually_mem hx'))
  have i : W ≤ U := fun y hy ↦ (h y hy).1
  have j : W ≤ V := fun y hy ↦ (h y hy).2
  rw [← map_germOs_res (homOfLE i) _ x hx'', ← map_germOs_res (homOfLE j) _ x hx'']
  erw [I.map_ideal i, I.map_ideal j]

lemma mem_ideal_iff {s : Γ(X, U)} :
    s ∈ I.ideal U ↔ ∀ (x : X) (hx : x ∈ U.1), X.germOs U x hx s ∈ I.stalk x := by
  refine ⟨fun hs x hx ↦ ?_, fun h ↦ mem_ideal_of_germs U.2 fun x hx ↦ ?_⟩
  · rw [← I.map_germOs_ideal U x hx]
    exact Ideal.mem_map_of_mem _ hs
  · rw [I.map_germOs_ideal]
    exact h x hx

lemma germOs_mem_stalk {s : Γ(X, U)} (hs : s ∈ I.ideal U) (x : X) (hx : x ∈ U.1) :
    X.germOs U x hx s ∈ I.stalk x :=
  I.mem_ideal_iff.mp hs x hx

lemma ideal_le_iff :
    I.ideal U ≤ J.ideal U ↔ ∀ x ∈ U.1, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y hy
    rw [← I.map_germOs_ideal U y hy, ← J.map_germOs_ideal U y hy]
    exact Ideal.map_mono h
  · intro h s hs
    exact J.mem_ideal_iff.mpr fun y hy ↦ h y hy (I.germOs_mem_stalk hs y hy)

lemma ideal_eq_iff :
    I.ideal U = J.ideal U ↔ ∀ x ∈ U.1, I.stalk x = J.stalk x := by
  simp only [le_antisymm_iff, ideal_le_iff, forall_and]

lemma le_iff_stalk : I ≤ J ↔ ∀ x, I.stalk x ≤ J.stalk x := by
  constructor
  · intro h y
    obtain ⟨V, hy⟩ := exists_mem_affine y
    exact (I.ideal_le_iff J).mp (h V) y hy
  · intro h V
    exact (I.ideal_le_iff J).mpr fun y _ ↦ h y

lemma stalk_mono : Monotone (stalk (X := X)) := fun _ _ h ↦ (le_iff_stalk _ _).mp h

lemma ext_stalk {I J : X.IdealSheafData} (h : ∀ x, I.stalk x = J.stalk x) : I = J :=
  le_antisymm ((le_iff_stalk _ _).mpr fun x ↦ (h x).le)
    ((le_iff_stalk _ _).mpr fun x ↦ (h x).ge)

lemma mem_support_iff_stalk_le :
    x ∈ I.support ↔ I.stalk x ≤ IsLocalRing.maximalIdeal _ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  rw [mem_support_iff_of_mem hx, mem_zeroLocus_iff,
    ← I.map_germOs_ideal V x hx, Ideal.map_le_iff_le_comap]
  exact ⟨fun h s hs ↦ mt (X.mem_basicOpen s x hx).mpr (h s hs),
    fun h s hs ↦ mt (X.mem_basicOpen s x hx).mp (h hs)⟩

lemma mem_support_iff_stalk_ne_top :
    x ∈ I.support ↔ I.stalk x ≠ ⊤ :=
  I.mem_support_iff_stalk_le.trans ⟨fun h ↦ ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top h, IsLocalRing.le_maximalIdeal⟩

variable (x)

@[simp] lemma stalk_top : stalk ⊤ x = ⊤ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_top _

@[simp] lemma stalk_bot : stalk ⊥ x = ⊥ := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_bot

@[simp] lemma stalk_sup : stalk (I ⊔ J) x = I.stalk x ⊔ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_sup ..

@[simp] lemma stalk_mul : stalk (I * J) x = I.stalk x * J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_mul ..

@[simp] lemma stalk_pow (n : ℕ) : stalk (I ^ n) x = I.stalk x ^ n := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  exact Ideal.map_pow ..

@[simp] lemma stalk_prod {ι : Type*} (s : Finset ι) (I : ι → X.IdealSheafData) :
    stalk (∏ i ∈ s, I i) x = ∏ i ∈ s, (I i).stalk x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih => simp only [Finset.prod_insert h, stalk_mul, ih]

@[simp] lemma stalk_iSup {ι : Sort*} (I : ι → X.IdealSheafData) :
    stalk (⨆ i, I i) x = ⨆ i, (I i).stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx, IdealSheafData.gci.gc.l_iSup,
    iSup_apply, Ideal.map_iSup]

@[simp] lemma stalk_inf :
    (I ⊓ J).stalk x = I.stalk x ⊓ J.stalk x := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_inf (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V) (J.ideal V)

@[simp] lemma stalk_radical :
    I.radical.stalk x = (I.stalk x).radical := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  simp only [← map_germOs_ideal _ V x hx]
  let := (X.germOs V x hx).toAlgebra
  have := isLocalization_germ V.2 x hx
  exact IsLocalization.map_radical (V.2.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (X.Os x) (I.ideal V)

end stalk

/-- An arbitrary family of ideals of stalks. -/
abbrev IdealFamily (X : Scheme.{u}) := (x : X) → Ideal (X.Os x)

section QC

variable {x : X} {I I' : IdealFamily X} {U V : X.Opens}

/-- A family of ideals is generated on `U` by sections of `J`. -/
def Represents (I : IdealFamily X) {U : X.Opens} (J : Ideal Γ(X, U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U), J.map (X.germOs U x hx) = I x

/-- A family of ideals is quasi-coherent at `x`. -/
def QCAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (J : Ideal Γ(X, U)), Represents I J

lemma represents_ideal (K : X.IdealSheafData) (U : X.affineOpens) :
    Represents K.stalk (K.ideal U) :=
  K.map_germOs_ideal U

lemma qcAt_stalk (K : X.IdealSheafData) (x : X) : QCAt x K.stalk := by
  obtain ⟨V, hx⟩ := exists_mem_affine x
  exact ⟨V, hx, _, K.represents_ideal V⟩

lemma Represents.res {J : Ideal Γ(X, U)} (h : Represents I J)
    (i : V ⟶ U) :
    Represents I (J.map (X.presheaf.map i.op).hom) :=
  fun y hy ↦ (map_germOs_res i J y hy).trans (h y (i.le hy))

lemma QCAt.eventually (h : QCAt x I) : ∀ᶠ y in 𝓝 x, QCAt y I := by
  obtain ⟨W,hx,J,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,J,h⟩

lemma QCAt.exists_affine_nhds (h : QCAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (J : Ideal Γ(X, U)), Represents I J := by
  obtain ⟨W,hx,J,h⟩ := h
  obtain ⟨U,hx,hU⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨U,hx,fun y hy ↦ (hU y hy).2,_, h.res (homOfLE fun y hy ↦ (hU y hy).1)⟩

lemma QCAt.congr (h : QCAt x I) (e : ∀ᶠ y in 𝓝 x, I y = I' y) : QCAt x I' := by
  obtain ⟨W,hx,e,J,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,J, fun y hy ↦ (h y hy).trans (e y hy)⟩

private def persist (I : IdealFamily X) (x : X) : Ideal (X.Os x) := {
  carrier := {a | ∃ s, X.RegAt x s ∧ s x = a ∧ ∀ᶠ y in 𝓝 x, s y ∈ I y}
  zero_mem' := ⟨_, X.regAt_zero x, rfl, .of_forall fun y ↦ (I y).zero_mem⟩
  , add_mem' := by
    rintro _ _ ⟨s,hs,rfl,h₁⟩ ⟨t,ht,rfl,h₂⟩
    exact ⟨_, hs.add ht, rfl, (h₁.and h₂).mono fun y hy ↦ (I y).add_mem hy.1 hy.2⟩
  smul_mem' := by
    rintro b _ ⟨t,ht,rfl,h₂⟩
    obtain ⟨s,hs,rfl⟩ := X.exists_regAt b
    exact ⟨_, hs.mul ht, rfl, h₂.mono fun y hy ↦ (I y).mul_mem_left (s y) hy⟩ }

private lemma le_persist (h : QCAt x I) : I x ≤ persist I x := by
  obtain ⟨W,hx,J,h⟩ := h
  rw [← h x hx, Ideal.map_le_iff_le_comap]
  intro t ht
  refine ⟨_, X.regOn_rawOf W t x hx, X.rawOf_apply t hx, ?_⟩
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  rw [X.rawOf_apply t hy, ← h y hy]
  exact Ideal.mem_map_of_mem _ ht

lemma QCAt.eventually_mem (h : QCAt x I) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I x) : ∀ᶠ y in 𝓝 x, s y ∈ I y := by
  obtain ⟨t,ht,e,h⟩ := le_persist h hx
  filter_upwards [ht.eventuallyEq hs e, h] with y e hy
  rwa [← e]

lemma eventually_mem_stalk (I : X.IdealSheafData) {s : X.Raw} (hs : X.RegAt x s)
    (hx : s x ∈ I.stalk x) : ∀ᶠ y in 𝓝 x, s y ∈ I.stalk y :=
  (I.qcAt_stalk x).eventually_mem hs hx

lemma QCAt.eventually_top (h : QCAt x I) (hx : I x = ⊤) :
    ∀ᶠ y in 𝓝 x, I y = ⊤ :=
  (h.eventually_mem (X.regAt_one x) (hx.ge Submodule.mem_top)).mono
    fun _ hy ↦ (Ideal.eq_top_iff_one _).mpr hy

lemma Represents.comap {J : Ideal Γ(X, U)} (h : Represents I J) (f : Y ⟶ X) :
    Represents (fun y ↦ (I (f y)).map (f.mapOs y)) (J.map (f.app U).hom) := by
  intro y hy
  dsimp only
  rw [← h (f y) hy, Ideal.map_map, Ideal.map_map]
  refine congrArg (fun φ : Γ(X, U) →+* Y.Os y ↦ J.map φ) (RingHom.ext fun t ↦ ?_)
  exact (f.mapOs_germOs U y hy t).symm

lemma QCAt.comap (f : Y ⟶ X) (y : Y) (h : QCAt (f y) I) :
    QCAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,J,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,h.comap f⟩

lemma compact_directed {Z : Type*} [TopologicalSpace Z] {s : Set Z} (hs : IsCompact s)
    {ι : Type*} [Nonempty ι] (p : ι → Z → Prop)
    (hd : Directed (· ≤ ·) p) (cov : ∀ z ∈ s, ∃ i, ∀ᶠ y in 𝓝 z, p i y) :
    ∃ i, ∀ z ∈ s, p i z := by
  obtain ⟨i,hi⟩ := hs.elim_directed_cover (fun i ↦ interior {z | p i z})
    (fun _ ↦ isOpen_interior) (by
      intro z hz
      obtain ⟨i,h⟩ := cov z hz
      exact Set.mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr h⟩)
    (fun i j ↦ by
      obtain ⟨k,h₁,h₂⟩ := hd i j
      exact ⟨k,interior_mono (fun z ↦ h₁ z), interior_mono (fun z ↦ h₂ z)⟩)
  exact ⟨i,fun _ hz ↦ interior_subset (hi hz)⟩

/-- Ideal defined by requiring membership in a family of ideals at every stalk in an open. -/
def sections (I : IdealFamily X) (U : X.Opens) : Ideal Γ(X, U) :=
  ⨅ (x : X) (hx : x ∈ U), (I x).comap (X.germOs U x hx)

lemma mem_sections {s : Γ(X, U)} :
    s ∈ sections I U ↔ ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ I x := by
  simp only [sections, Ideal.mem_iInf, Ideal.mem_comap]

lemma Represents.sections_eq (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) : sections I U = J := by
  refine le_antisymm (fun s hs ↦ mem_ideal_of_germs hU fun y hy ↦ ?_)
    (fun s hs ↦ mem_sections.mpr fun y hy ↦ ?_)
  · rw [h y hy]
    exact mem_sections.mp hs y hy
  · rw [← h y hy]
    exact Ideal.mem_map_of_mem _ hs

private lemma Represents.exists_power (hU : IsAffineOpen U) {J : Ideal Γ(X, U)}
    (h : Represents I J) (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let i := homOfLE (X.basicOpen_le f)
  have hm : X.presheaf.map i.op s ∈ J.map (X.presheaf.map i.op).hom := by
    rw [← (h.res i).sections_eq (hU.basicOpen f)]
    refine mem_sections.mpr fun y hy ↦ ?_
    rw [X.germOs_res i y hy]
    exact hs y _ ((X.mem_basicOpen f y _).mp hy)
  have := hU.isLocalization_basicOpen f
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (.powers f) Γ(X, X.basicOpen f) J s).mp hm
  rw [h.sections_eq hU]
  exact ⟨n,hn⟩

lemma exists_power_mem_sections (hc : IsCompact (U : Set X)) (h : ∀ x ∈ U, QCAt x I)
    (s f : Γ(X, U))
    (hs : ∀ (x : X) (hx : x ∈ U),
      IsUnit (X.germOs U x hx f) → X.germOs U x hx s ∈ I x) :
    ∃ n : ℕ, f ^ n * s ∈ sections I U := by
  let p (n : ℕ) (x : X) := ∀ hx : x ∈ U, X.germOs U x hx (f ^ n * s) ∈ I x
  suffices ∃ n, ∀ x ∈ U, p n x by
    obtain ⟨n,hn⟩ := this
    exact ⟨n, mem_sections.mpr fun x hx ↦ hn x hx hx⟩
  refine compact_directed hc p (Monotone.directed_le ?_) ?_
  · intro m n hm y hy hy'
    rw [← Nat.sub_add_cancel hm, pow_add, mul_assoc, map_mul]
    exact (I y).mul_mem_left _ (hy hy')
  · intro y hy
    obtain ⟨W,hy,r,J,hJ⟩ := (h y hy).exists_affine_nhds (U.isOpen.eventually_mem hy)
    let i : W.1 ⟶ U := homOfLE fun z ↦ r z
    obtain ⟨n,hn⟩ := hJ.exists_power W.2 (X.presheaf.map i.op s) (X.presheaf.map i.op f)
      (fun z hz ↦ by
        rw [X.germOs_res i z hz, X.germOs_res i z hz]
        exact hs z _)
    refine ⟨n, (W.1.isOpen.eventually_mem hy).mono fun z hz _ ↦ ?_⟩
    rw [← X.germOs_res i z hz, map_mul, map_pow]
    exact mem_sections.mp hn z hz

lemma germ_fraction (hU : IsAffineOpen U) (hx : x ∈ U) (a : X.Os x) :
    ∃ (b : X.Os x) (s : Γ(X, U)), IsUnit b ∧ b * a = X.germOs U x hx s := by
  let := (X.germOs U x hx).toAlgebra
  have := isLocalization_germ hU x hx
  obtain ⟨⟨s,t⟩,h⟩ := IsLocalization.surj
    (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl a
  exact ⟨_, s, IsLocalization.map_units _ t, (mul_comm ..).trans h⟩

lemma represents_sections (hU : IsAffineOpen U) (h : ∀ x ∈ U, QCAt x I) :
    Represents I (sections I U) := by
  intro x hx
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun _ hs ↦ mem_sections.mp hs x hx) ?_
  intro a ha
  obtain ⟨b,s,hb,e⟩ := germ_fraction hU hx a
  rw [← Ideal.unit_mul_mem_iff_mem _ hb, e] at ha ⊢
  have he := (h x hx).eventually_mem (X.regOn_rawOf U s x hx)
    (by rwa [X.rawOf_apply s hx])
  obtain ⟨W,hx',hW⟩ := exists_affine_nhds he
  obtain ⟨f,hf,hxf⟩ := hU.exists_basicOpen_le (V := W.1) ⟨x,hx'⟩ hx
  obtain ⟨n,hn⟩ := exists_power_mem_sections hU.isCompact h s f
    (fun y hy hu ↦ by
      rw [← X.rawOf_apply s hy]
      exact hW y (hf ((X.mem_basicOpen f y hy).mpr hu)))
  have hu : IsUnit (X.germOs U x hx f) := (X.mem_basicOpen f x hx).mp hxf
  rw [← Ideal.unit_mul_mem_iff_mem _ (hu.pow n), ← map_pow, ← map_mul]
  exact Ideal.mem_map_of_mem _ hn

/-- Construct a quasi-coherent ideal from stalks that are locally generated by sections. -/
def ofStalk (I : IdealFamily X) (h : ∀ x, QCAt x I) : X.IdealSheafData where
  ideal W := sections I W
  map_ideal_basicOpen W f :=
    (((represents_sections W.2 (fun y _ ↦ h y)).res
      (homOfLE (X.basicOpen_le f))).sections_eq (W.2.basicOpen f)).symm

lemma ofStalk_ideal (h : ∀ x, QCAt x I) (W : X.affineOpens) :
    (ofStalk I h).ideal W = sections I W := rfl

@[simp] lemma stalk_ofStalk (h : ∀ x, QCAt x I) : (ofStalk I h).stalk = I := by
  funext y
  obtain ⟨W, hy⟩ := exists_mem_affine y
  rw [← map_germOs_ideal _ W y hy, ofStalk_ideal]
  exact represents_sections W.2 (fun z _ ↦ h z) y hy

@[simp] lemma sections_stalk (I : X.IdealSheafData) (W : X.affineOpens) :
    sections I.stalk W = I.ideal W :=
  (I.represents_ideal W).sections_eq W.2

end QC

end IdealSheafData

open IdealSheafData

namespace Hom

variable (f : X ⟶ Y)

private lemma mem_ker_app_iff (U : Y.Opens) (t : Γ(Y, U)) :
    t ∈ RingHom.ker (f.app U).hom ↔
      ∀ (x : X) (hx : f x ∈ U), Y.germOs U (f x) hx t ∈ RingHom.ker (f.mapOs x) := by
  constructor
  · intro h x hx
    have h : f.app U t = 0 := RingHom.mem_ker.mp h
    rw [RingHom.mem_ker, f.mapOs_germOs, h, map_zero]
  · intro h
    apply RingHom.mem_ker.mpr
    change f.app U t = 0
    refine X.germOs_ext fun x hx ↦ ?_
    rw [map_zero, ← f.mapOs_germOs U x hx]
    exact RingHom.mem_ker.mp (h x hx)

lemma stalk_ker_le (x : X) : f.ker.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  obtain ⟨U,hx⟩ := exists_mem_affine (f x)
  rw [← f.ker.map_germOs_ideal U _ hx, Ideal.map_le_iff_le_comap]
  intro t ht
  exact (f.mem_ker_app_iff U t).mp (f.ideal_ker_le U ht) x hx

lemma le_ker_iff_stalk (I : Y.IdealSheafData) :
    I ≤ f.ker ↔ ∀ x, I.stalk (f x) ≤ RingHom.ker (f.mapOs x) := by
  refine ⟨fun h x ↦ (stalk_mono h _).trans (f.stalk_ker_le x), fun h ↦ ?_⟩
  exact le_ofIdeals_iff.mpr fun U t ht ↦ (f.mem_ker_app_iff U t).mpr fun x hx ↦
    h x (I.germOs_mem_stalk ht _ hx)

lemma mem_stalk_ker_iff [QuasiCompact f] {y : Y} {s : Y.Raw}
    (hs : Y.RegAt y s) :
    s y ∈ f.ker.stalk y ↔ ∀ᶠ x in Filter.comap f (𝓝 y), f.rawMap s x = 0 := by
  constructor
  · intro h
    exact ⟨{z | s z ∈ f.ker.stalk z}, f.ker.eventually_mem_stalk hs h,
      fun x hx ↦ RingHom.mem_ker.mp (f.stalk_ker_le x hx)⟩
  · rintro ⟨V,hV,h⟩
    obtain ⟨U,hy,hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
    have hreg : Y.RegOn U s := fun z hz ↦ (hU z hz).2
    obtain ⟨t,ht⟩ := hreg.exists_section
    rw [← ht y hy]
    refine f.ker.germOs_mem_stalk (U := U) ?_ y hy
    rw [ker_apply, f.mem_ker_app_iff]
    intro x hx
    rw [ht _ hx]
    exact RingHom.mem_ker.mpr (@h x (hU _ hx).1)

lemma stalk_ker_of_isInducing [QuasiCompact f] (hf : IsInducing f) (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) := by
  refine le_antisymm (f.stalk_ker_le x) ?_
  intro a ha
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt a
  rw [f.mem_stalk_ker_iff hs, ← hf.nhds_eq_comap]
  exact (hs.map f x).eventuallyEq (X.regAt_zero x) (RingHom.mem_ker.mp ha)

lemma stalk_ker [IsClosedImmersion f] (x : X) :
    f.ker.stalk (f x) = RingHom.ker (f.mapOs x) :=
  f.stalk_ker_of_isInducing f.isClosedEmbedding.isInducing x

lemma stalk_ker' [IsClosedImmersion f] (x : X) (y : Y) (h : f x = y) :
    f.ker.stalk y = RingHom.ker (f.mapOs' x y h) := by
  subst y; exact f.stalk_ker x

end Hom

namespace IdealSheafData

lemma ker_mapOs_subschemeι (I : X.IdealSheafData) (x : I.subscheme) :
    RingHom.ker (I.subschemeι.mapOs x) = I.stalk (I.subschemeι x) := by
  rw [← I.subschemeι.stalk_ker, ker_subschemeι]

variable (I : Y.IdealSheafData) (f : X ⟶ Y)

lemma comap_le_iff_stalk (J : X.IdealSheafData) :
    I.comap f ≤ J ↔ ∀ x, (I.stalk (f x)).map (f.mapOs x) ≤ J.stalk x := by
  rw [← le_map_iff_comap_le, map, Hom.le_ker_iff_stalk]
  have e (y : J.subscheme) :
      I.stalk ((J.subschemeι ≫ f) y) ≤ RingHom.ker ((J.subschemeι ≫ f).mapOs y) ↔
      (I.stalk (f (J.subschemeι y))).map (f.mapOs (J.subschemeι y)) ≤
        J.stalk (J.subschemeι y) := by
    rw [Ideal.map_le_iff_le_comap, ← ker_mapOs_subschemeι, RingHom.comap_ker, Hom.comp_mapOs]
    rfl
  refine ⟨fun h x ↦ ?_, fun h y ↦ (e y).mpr (h _)⟩
  by_cases hx : J.stalk x = ⊤
  · exact le_top.trans hx.ge
  obtain ⟨y,rfl⟩ := J.range_subschemeι.ge (J.mem_support_iff_stalk_ne_top.mpr hx)
  exact (e y).mp (h y)

@[simp] lemma stalk_comap (x : X) :
    (I.comap f).stalk x = (I.stalk (f x)).map (f.mapOs x) := by
  refine le_antisymm ?_ ((I.comap_le_iff_stalk f _).mp le_rfl x)
  have h y := (I.qcAt_stalk _).comap f y
  have hle : I.comap f ≤ ofStalk _ h :=
    (I.comap_le_iff_stalk f _).mpr fun y ↦ by rw [stalk_ofStalk]
  have := stalk_mono hle x
  rw [stalk_ofStalk] at this
  exact this

lemma stalk_comap' (x : X) (y : Y) (h : f x = y) :
    (I.comap f).stalk x = (I.stalk y).map (f.mapOs' x y h) := by
  subst y; exact I.stalk_comap f x

lemma comap_eq_bot_iff : I.comap f = ⊥ ↔ I ≤ f.ker := by
  rw [← le_bot_iff, ← le_map_iff_comap_le, map_bot]

@[simp] lemma comap_mul (I J : Y.IdealSheafData) (f : X ⟶ Y) :
    (I * J).comap f = I.comap f * J.comap f :=
  ext_stalk fun _ ↦ by simp [Ideal.map_mul]

@[simp] lemma comap_pow (n : ℕ) :
    (I ^ n).comap f = I.comap f ^ n :=
  ext_stalk fun _ ↦ by simp [Ideal.map_pow]

@[simp] lemma comap_prod {ι : Type*} (s : Finset ι) (I : ι → Y.IdealSheafData) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comap_top]
  | @insert i s h ih => simp only [Finset.prod_insert h, comap_mul, ih]

lemma ideal_comap (U : Y.affineOpens) (V : X.affineOpens) (e : V.1 ≤ f ⁻¹ᵁ U) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U V e).hom := by
  have h := ((I.represents_ideal U).comap f).res (homOfLE e)
  rw [Ideal.map_map] at h
  refine ideal_ext V.2 fun x hx ↦ ?_
  rw [map_germOs_ideal, stalk_comap]
  exact (h x hx).symm

end IdealSheafData

end AlgebraicGeometry.Scheme

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Ideal.FG
section

/-! # Ideals of finite type and effective Cartier divisors
* `IdealSheafData.fg_iff`: finite generation over affines is local.
* `IdealSheafData.FGAt`: local predicate on families of ideals,
  with methods such as `FGAt.eventually_eq` for spreading out equality.
* `IdealSheafData.isCartier_iff`: criterion by local equations.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X} {U : X.Opens}

section FGAt

variable {I J : IdealFamily X}

/-- A family of ideals is quasi-coherent of finite type at `x`. -/
def FGAt (x : X) (I : IdealFamily X) : Prop :=
  ∃ (U : X.Opens) (_ : x ∈ U) (K : Ideal Γ(X, U)), K.FG ∧ Represents I K

lemma FGAt.qcAt (h : FGAt x I) : QCAt x I := by
  obtain ⟨W,hx,K,-,h⟩ := h
  exact ⟨W,hx,K,h⟩

lemma FGAt.fg (h : FGAt x I) : (I x).FG := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  rw [← h x hx]
  exact Ideal.FG.map hK _

lemma FGAt.eventually (h : FGAt x I) : ∀ᶠ y in 𝓝 x, FGAt y I := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  exact (W.isOpen.eventually_mem hx).mono fun _ hy ↦ ⟨W,hy,K,hK,h⟩

lemma FGAt.exists_affine_nhds (h : FGAt x I)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y)
      (K : Ideal Γ(X, U)), K.FG ∧ Represents I K := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV⟩ := IdealSheafData.exists_affine_nhds ((W.isOpen.eventually_mem hx).and hp)
  exact ⟨V,hx,fun y hy ↦ (hV y hy).2, _, Ideal.FG.map hK _,
    h.res (homOfLE fun y hy ↦ (hV y hy).1)⟩

lemma FGAt.congr (h : FGAt x I) (e : ∀ᶠ y in 𝓝 x, I y = J y) : FGAt x J := by
  obtain ⟨W,hx,e,K,hK,h⟩ := h.exists_affine_nhds e
  exact ⟨W,hx,K,hK, fun y hy ↦ (h y hy).trans (e y hy)⟩

lemma FGAt.exists_span (h : FGAt x I) :
    ∃ (n : ℕ) (s : Fin n → X.Raw), (∀ i, X.RegAt x (s i)) ∧
      ∀ᶠ y in 𝓝 x, I y = Ideal.span (Set.range fun i ↦ s i y) := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨n,t,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  refine ⟨n,fun i ↦ X.rawOf W (t i),fun i ↦ X.regOn_rawOf W (t i) x hx,?_⟩
  change Ideal.span _ = K at e
  filter_upwards [W.isOpen.mem_nhds hx] with y hy
  simp only [X.rawOf_apply _ hy, ← h y hy, ← e, Ideal.map_span, ← Set.range_comp,
    Function.comp_def]

lemma fgAt_span {ι : Sort*} [FinitePi46 ι] {s : ι → X.Raw} (h : ∀ i, X.RegAt x (s i)) :
    FGAt x (fun y ↦ Ideal.span (Set.range fun i ↦ s i y)) := by
  obtain ⟨W,hx,hW⟩ := exists_affine_nhds (eventually_all.mpr fun i ↦ (h i).eventually)
  have hreg i : X.RegOn W (s i) := fun y hy ↦ hW y hy i
  refine ⟨W,hx, Ideal.span (Set.range fun i ↦ (hreg i).sectionOf),
    Submodule.fg_span (Set.finite_range _), fun y hy ↦ ?_⟩
  simp only [Ideal.map_span, ← Set.range_comp, Function.comp_def, RegOn.germOs_sectionOf]

lemma fgAt_span_singleton {s : X.Raw} (h : X.RegAt x s) :
    FGAt x (fun y ↦ Ideal.span {s y}) := by
  simpa only [Set.range_const] using
    (fgAt_span (s := fun _ : Unit ↦ s) fun _ ↦ h)

lemma FGAt.eventually_le (h : FGAt x I) (h' : QCAt x J) (hle : I x ≤ J x) :
    ∀ᶠ y in 𝓝 x, I y ≤ J y := by
  obtain ⟨n,s,hs,e⟩ := h.exists_span
  rw [e.self_of_nhds, Ideal.span_le] at hle
  filter_upwards [e, eventually_all.mpr fun i ↦ h'.eventually_mem (hs i) (hle ⟨i,rfl⟩)]
    with y he hy
  rw [he, Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  exact hy i

lemma FGAt.eventually_eq (h : FGAt x I) (h' : FGAt x J) (he : I x = J x) :
    ∀ᶠ y in 𝓝 x, I y = J y :=
  ((h.eventually_le h'.qcAt he.le).and (h'.eventually_le h.qcAt he.ge)).mono
    fun _ hy ↦ le_antisymm hy.1 hy.2

lemma FGAt.comap (f : Y ⟶ X) (y : Y) (h : FGAt (f y) I) :
    FGAt y (fun z ↦ (I (f z)).map (f.mapOs z)) := by
  obtain ⟨W,hy,K,hK,h⟩ := h
  exact ⟨f ⁻¹ᵁ W,hy,_,Ideal.FG.map hK _,h.comap f⟩

lemma QCAt.fgAt [IsLocallyNoetherian X] (h : QCAt x I) : FGAt x I := by
  obtain ⟨W,hx,-,K,h⟩ := h.exists_affine_nhds (eventually_true _)
  have := IsLocallyNoetherian.component_noetherian W
  exact ⟨W,hx,K, IsNoetherian.noetherian _, h⟩

lemma FGAt.exists₂ (h : FGAt x I) (h' : FGAt x J) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (K L : Ideal Γ(X, U)),
      K.FG ∧ Represents I K ∧ L.FG ∧ Represents J L := by
  obtain ⟨W,hx,K,hK,h⟩ := h
  obtain ⟨V,hx,hV,L,hL,h'⟩ := h'.exists_affine_nhds (W.isOpen.eventually_mem hx)
  exact ⟨V,hx,_,L, Ideal.FG.map hK _, h.res (homOfLE fun y ↦ hV y), hL,h'⟩

lemma fgAt_top (x : X) : FGAt x (fun _ ↦ ⊤) :=
  ⟨⊤, trivial, ⊤, Ideal.fg_top _, fun _ _ ↦ Ideal.map_top _⟩

lemma fgAt_bot (x : X) : FGAt x (fun _ ↦ ⊥) :=
  ⟨⊤, trivial, ⊥, Submodule.fg_bot, fun _ _ ↦ Ideal.map_bot⟩

lemma FGAt.sup (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y ⊔ J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K ⊔ L,Submodule.FG.sup hK hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_sup, h y hy, h' y hy]

lemma FGAt.mul (h : FGAt x I) (h' : FGAt x J) : FGAt x (fun y ↦ I y * J y) := by
  obtain ⟨W,hx,K,L,hK,h,hL,h'⟩ := h.exists₂ h'
  refine ⟨W,hx,K * L,hK.mul hL, fun y hy ↦ ?_⟩
  rw [Ideal.map_mul, h y hy, h' y hy]

lemma FGAt.pow (h : FGAt x I) (n : ℕ) : FGAt x (fun y ↦ I y ^ n) := by
  induction n with
  | zero => simpa using fgAt_top x
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

end FGAt

lemma exists_fg_subideal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (K : Ideal R) (h : (K.map φ).FG) :
    ∃ L : Ideal R, L ≤ K ∧ L.FG ∧ K.map φ ≤ L.map φ := by
  obtain ⟨s,hs,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S)
    (φ '' (K : Set R))).mp h
  change K.map φ = Ideal.span (s : Set S) at e
  choose a ha hφ using fun i : s => hs i.2
  refine ⟨Ideal.span (Set.range a), Ideal.span_le.mpr ?_,
    Submodule.fg_span (Set.finite_range _), ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ha i
  · rw [e, Ideal.map_span]
    exact Ideal.span_mono fun x hx ↦ ⟨_, ⟨⟨x,hx⟩,rfl⟩, hφ ⟨x,hx⟩⟩

lemma Represents.fg {I : IdealFamily X} (hU : IsAffineOpen U) {K : Ideal Γ(X, U)}
    (h : Represents I K) (hfg : ∀ x ∈ U, FGAt x I) :
    K.FG := by
  classical
  let T := {L : Ideal Γ(X, U) // L ≤ K ∧ L.FG}
  have : Nonempty T := ⟨⟨⊥, bot_le, Submodule.fg_bot⟩⟩
  let p (L : T) (x : X) := ∀ hx : x ∈ U, I x ≤ L.1.map (X.germOs U x hx)
  have hd : Directed (· ≤ ·) p := by
    have hm (L M : T) (hle : L.1 ≤ M.1) : p L ≤ p M :=
      fun _ h hx ↦ (h hx).trans (Ideal.map_mono hle)
    intro L M
    exact ⟨⟨_,sup_le L.2.1 M.2.1, Submodule.FG.sup L.2.2 M.2.2⟩,
      hm _ _ le_sup_left, hm _ _ le_sup_right⟩
  have cov (x : X) (hx : x ∈ U) : ∃ L, ∀ᶠ y in 𝓝 x, p L y := by
    obtain ⟨L,hL,hf,e⟩ := exists_fg_subideal (X.germOs U x hx) K
      (by rw [h x hx]; exact (hfg x hx).fg)
    let J y := if hy : y ∈ U then L.map (X.germOs U y hy) else ⊥
    have hJ : QCAt x J := ⟨U,hx,L,fun y hy ↦ by simp [J,hy]⟩
    rw [h x hx] at e
    refine ⟨⟨L,hL,hf⟩, ((hfg x hx).eventually_le hJ (by simpa [J,hx])).mono fun y hy hys ↦ ?_⟩
    simpa [J,hys] using hy
  obtain ⟨L,hL⟩ := compact_directed hU.isCompact p hd cov
  have e : K = L.1 :=
    ideal_ext hU fun x hx ↦ le_antisymm
      ((h x hx).le.trans (hL x hx hx)) (Ideal.map_mono L.2.1)
  rw [e]
  exact L.2.2

section FG

variable {I J : X.IdealSheafData}

lemma FG.fgAt (h : I.FG) (x : X) : FGAt x I.stalk := by
  obtain ⟨W,hx⟩ := exists_mem_affine x
  exact ⟨W,hx,_,h W,I.represents_ideal W⟩

lemma fg_iff : I.FG ↔ ∀ x, FGAt x I.stalk :=
  ⟨FG.fgAt, fun h W ↦ (I.represents_ideal W).fg W.2 fun x _ ↦ h x⟩

lemma fg (I : X.IdealSheafData) [IsLocallyNoetherian X] : I.FG :=
  fg_iff.mpr fun x ↦ (I.qcAt_stalk x).fgAt

lemma FG.fg_stalk (h : I.FG) (x : X) : (I.stalk x).FG :=
  (h.fgAt x).fg

lemma FG.eventually_stalk_le (h : I.FG) (hle : I.stalk x ≤ J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y ≤ J.stalk y :=
  (h.fgAt x).eventually_le (J.qcAt_stalk x) hle

lemma FG.eventually_stalk_eq (h : I.FG) (h' : J.FG) (e : I.stalk x = J.stalk x) :
    ∀ᶠ y in 𝓝 x, I.stalk y = J.stalk y :=
  (h.fgAt x).eventually_eq (h'.fgAt x) e

lemma FG.comap (h : I.FG) (f : Y ⟶ X) : (I.comap f).FG :=
  fg_iff.mpr fun y ↦ ((h.fgAt _).comap f y).congr (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)

lemma fg_top : (⊤ : X.IdealSheafData).FG := fun _ ↦ Ideal.fg_top _

lemma fg_bot : (⊥ : X.IdealSheafData).FG := fun _ ↦ Submodule.fg_bot

lemma FG.sup (h : I.FG) (h' : J.FG) : (I ⊔ J).FG :=
  fun U ↦ Submodule.FG.sup (h U) (h' U)

lemma FG.mul (h : I.FG) (h' : J.FG) : (I * J).FG :=
  fun U ↦ (h U).mul (h' U)

lemma FG.pow (h : I.FG) (n : ℕ) : (I ^ n).FG := by
  induction n with
  | zero => rw [pow_zero]; exact fg_top
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma fg_ideal_iff (W : X.affineOpens) :
    (I.ideal W).FG ↔ ∀ x ∈ W.1, FGAt x I.stalk :=
  ⟨fun h _ hx ↦ ⟨W,hx,_,h,I.represents_ideal W⟩,
    (I.represents_ideal W).fg W.2⟩

lemma fg_iff_of_isAffine [IsAffine X] :
    I.FG ↔ (I.ideal ⟨⊤, isAffineOpen_top _⟩).FG :=
  ⟨fun h ↦ h _, fun h ↦ fg_iff.mpr fun x ↦ (fg_ideal_iff _).mp h x trivial⟩

lemma fgAt_comap_iff (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f] (y : Y) :
    FGAt y (I.comap f).stalk ↔ FGAt (f y) I.stalk := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comap f y).congr
    (.of_forall fun _ ↦ (I.stalk_comap _ _).symm)⟩
  obtain ⟨W,hy,hW⟩ := exists_affine_nhds h.eventually
  let V : X.affineOpens := ⟨f ''ᵁ W.1, W.2.image_of_isOpenImmersion f⟩
  refine (fg_ideal_iff V).mp ?_ (f y) ⟨y,hy,rfl⟩
  have h' := (fg_ideal_iff W).mpr hW
  rw [ideal_comap_of_isOpenImmersion] at h'
  rw [← Ideal.map_comap_of_surjective (f.appIso W).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).2 (I.ideal V)]
  exact Ideal.FG.map h' _

end FG

open scoped nonZeroDivisors

section principal

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A principal ideal defined by a nonzerodivisor. -/
def PrincipalCartier (I : Ideal R) : Prop :=
  ∃ a ∈ R⁰, I = Ideal.span {a}

namespace PrincipalCartier
variable {I J : Ideal R}

lemma of_le_span (h : PrincipalCartier I) {a : R} (hle : I ≤ Ideal.span {a}) : a ∈ R⁰ := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨c,rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
  exact (mul_mem_nonZeroDivisors.mp hb).1

lemma top : PrincipalCartier (⊤ : Ideal R) :=
  ⟨1, one_mem _, Ideal.span_singleton_one.symm⟩

lemma mul (h : PrincipalCartier I) (h' : PrincipalCartier J) : PrincipalCartier (I * J) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨_, mul_mem ha hb, Ideal.span_singleton_mul_span_singleton _ _⟩

lemma pow (h : PrincipalCartier I) (n : ℕ) : PrincipalCartier (I ^ n) := by
  induction n with
  | zero => simpa using top (R := R)
  | succ n ih => rw [pow_succ]; exact ih.mul h

end PrincipalCartier

lemma nonZeroDivisors_flat (φ : R →+* S) (hφ : φ.Flat) {a : R}
    (ha : a ∈ R⁰) : φ a ∈ S⁰ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  have h : IsSMulRegular R a := fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).mp
  have h' : IsSMulRegular S (φ a) := IsSMulRegular.of_flat (S := S) h
  rw [mem_nonZeroDivisors_iff_left]
  exact fun _ e ↦ h' (e.trans (mul_zero _).symm)

lemma PrincipalCartier.map {I : Ideal R} (h : PrincipalCartier I) (φ : R →+* S)
    (hφ : φ.Flat) : PrincipalCartier (I.map φ) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨φ a, nonZeroDivisors_flat φ hφ ha, by rw [Ideal.map_span, Set.image_singleton]⟩

lemma PrincipalCartier.of_map {I : Ideal R} (φ : R →+* S) (hφ : Function.Bijective φ)
    (h : PrincipalCartier (I.map φ)) : PrincipalCartier I := by
  let e := RingEquiv.ofBijective φ hφ
  have h' := h.map e.symm.toRingHom (RingHom.Flat.of_bijective e.symm.bijective)
  have he : e.symm.toRingHom.comp φ = RingHom.id _ :=
    RingHom.ext fun x ↦ e.symm_apply_apply x
  rwa [Ideal.map_map, he, Ideal.map_id] at h'

end principal

lemma nonZeroDivisors_of_germOs (s : Γ(X, U))
    (h : ∀ (x : X) (hx : x ∈ U), X.germOs U x hx s ∈ (X.Os x)⁰) :
    s ∈ (Γ(X, U))⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  refine X.germOs_ext fun y hy ↦ (mul_cancel_left_mem_nonZeroDivisors (h y hy)).mp ?_
  rw [← map_mul, ← map_mul, ha, mul_zero]

lemma flat_germOs (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.germOs U x hx).Flat := by
  let := (X.germOs U x hx).toAlgebra
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal
  have : IsLocalization p.primeCompl (X.Os x) := hU.isLocalization_stalk ⟨x,hx⟩
  exact IsLocalization.flat _ p.primeCompl

section Cartier

variable {I J : X.IdealSheafData}

lemma IsCartier.principal (h : I.IsCartier) (x : X) : PrincipalCartier (I.stalk x) :=
  h.exists_stalk x

lemma IsCartier.exists_span (h : I.IsCartier) (x : X) :
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰ := by
  obtain ⟨a,-,e⟩ := h.exists_stalk x
  obtain ⟨s,hs,rfl⟩ := X.exists_regAt a
  exact ⟨s,hs, ((h.fg.fgAt x).eventually_eq (fgAt_span_singleton hs) e).mono fun y hy ↦
    ⟨hy,(h.principal y).of_le_span hy.le⟩⟩

lemma isCartier_of_exists_span (h : ∀ x : X,
    ∃ s, X.RegAt x s ∧ ∀ᶠ y in 𝓝 x, I.stalk y = Ideal.span {s y} ∧ s y ∈ (X.Os y)⁰) :
    I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨s,hs,e⟩ := h x
    exact (fgAt_span_singleton hs).congr (e.mono fun _ hy ↦ hy.1.symm)
  · obtain ⟨s,-,e⟩ := h x
    exact ⟨s x,e.self_of_nhds.2,e.self_of_nhds.1⟩

lemma IsCartier.exists_affine_nhds (h : I.IsCartier)
    {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (_ : ∀ y ∈ U.1, p y) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  obtain ⟨s,hs,e⟩ := h.exists_span x
  obtain ⟨W,hx,hW⟩ := IdealSheafData.exists_affine_nhds ((hp.and hs.eventually).and e)
  have hr : X.RegOn W s := fun y hy ↦ (hW y hy).1.2
  obtain ⟨a,ha⟩ := hr.exists_section
  refine ⟨W,hx,fun y hy ↦ (hW y hy).1.1,a, nonZeroDivisors_of_germOs a (fun y hy ↦ ?_),
    ideal_ext W.2 fun y hy ↦ ?_⟩
  · rw [ha]; exact (hW y hy).2.2
  · rw [map_germOs_ideal, Ideal.map_span, Set.image_singleton, ha]
    exact (hW y hy).2.1

lemma isCartier_iff : I.IsCartier ↔
    ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
      a ∈ (Γ(X, U))⁰ ∧ I.ideal U = Ideal.span {a} := by
  constructor
  · intro h x
    obtain ⟨W,hx,-,a,ha⟩ := h.exists_affine_nhds (x := x) (eventually_true _)
    exact ⟨W,hx,a,ha⟩
  · intro h
    refine isCartier_of_exists_span fun x ↦ ?_
    obtain ⟨W,hx,a,ha,e⟩ := h x
    refine ⟨_, X.regOn_rawOf W a x hx, (W.1.isOpen.eventually_mem hx).mono fun y hy ↦ ?_⟩
    rw [X.rawOf_apply a hy, ← map_germOs_ideal I W y hy, e,
      Ideal.map_span, Set.image_singleton]
    exact ⟨rfl, nonZeroDivisors_flat _ (flat_germOs W.2 y hy) ha⟩

lemma isCartier_top : (⊤ : X.IdealSheafData).IsCartier := by
  refine ⟨fg_top, fun x ↦ ?_⟩
  rw [stalk_top]
  exact PrincipalCartier.top

lemma IsCartier.mul (h : I.IsCartier) (h' : J.IsCartier) : (I * J).IsCartier := by
  refine ⟨h.fg.mul h'.fg, fun x ↦ ?_⟩
  rw [stalk_mul]
  exact (h.principal x).mul (h'.principal x)

lemma IsCartier.pow (h : I.IsCartier) (n : ℕ) : (I ^ n).IsCartier := by
  refine ⟨h.fg.pow n, fun x ↦ ?_⟩
  rw [stalk_pow]
  exact (h.principal x).pow n

lemma IsCartier.comap (h : I.IsCartier) (f : Y ⟶ X) [Flat f] :
    (I.comap f).IsCartier := by
  refine ⟨h.fg.comap f, fun y ↦ ?_⟩
  rw [stalk_comap]
  exact (h.principal _).map (f.mapOs y) (Flat.stalkMap f y)

lemma isCartier_of_openImmersion (h : ∀ x : X,
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : IsOpenImmersion f),
      x ∈ Set.range f ∧ (I.comap f).IsCartier) : I.IsCartier := by
  refine ⟨fg_iff.mpr fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    exact (fgAt_comap_iff I f y).mp (h.fg.fgAt y)
  · obtain ⟨Y,f,hf,⟨y,rfl⟩,h⟩ := h x
    have h' := h.principal y
    rw [stalk_comap] at h'
    exact PrincipalCartier.of_map (f.mapOs y)
      (ConcreteCategory.bijective_of_isIso (f.stalkMap y)) h'

lemma isCartier_iff_openCover (𝒰 : X.OpenCover) :
    I.IsCartier ↔ ∀ i, (I.comap (𝒰.f i)).IsCartier := by
  refine ⟨fun h i ↦ h.comap _, fun h ↦ isCartier_of_openImmersion fun x ↦ ?_⟩
  obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
  exact ⟨_,𝒰.f i,inferInstance,⟨y,rfl⟩,h i⟩

end Cartier

end AlgebraicGeometry.Scheme.IdealSheafData

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Ideal.Smooth
section

/-! # Smoothly generated ideals -/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace RingHom

open MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A]
  {f : R →+* A} {z : ι → A}

lemma FormalCoord.smooth_eval₂ [FinitePi46 ι] (h : f.FormalCoord z)
    (hf : f.FinitePresentation) : (eval₂Hom f z).Smooth := by
  have hp : (eval₂Hom f z).FinitePresentation :=
    .of_comp_finiteType C (by rwa [eval₂Hom_comp_C])
      (finiteType_algebraMap.mpr inferInstance)
  let := (eval₂Hom f z).toAlgebra
  exact ⟨h,hp⟩

lemma FormalCoord.mem_nonZeroDivisors (h : f.FormalCoord z)
    (hf : f.FinitePresentation) (i : ι) : z i ∈ A⁰ := by
  let t := z ∘ fun _ : Unit ↦ i
  have ht : f.FormalCoord t := h.restrict (Function.injective_of_subsingleton _)
  have hx : X () ∈ (MvPolynomial Unit R)⁰ := isRegular_X.mem_nonZeroDivisors
  have := AlgebraicGeometry.Scheme.IdealSheafData.nonZeroDivisors_flat _
    (ht.smooth_eval₂ hf).flat hx
  simpa [t] using this

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X}

open IdealSheafData

lemma Coord.mem_nonZeroDivisors {ι : Type*} {z : ι → X.Os x}
    (h : f.Coord x z) (i : ι) : z i ∈ (X.Os x)⁰ := by
  obtain ⟨U,hU,hx,-⟩ := exists_isAffineOpen_mem_and_subset
    (show f x ∈ (⊤ : S.Opens) from trivial)
  obtain ⟨V,hv,e,t,-,hV,ht,hp,hc⟩ :=
    (h.restrict (Function.injective_of_subsingleton (fun _ : Unit ↦ i))).exists_affine
      hU hx (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← show _ = z i from ht ()]
  exact nonZeroDivisors_flat _ (flat_germOs hV x hv)
    (hc.mem_nonZeroDivisors hp ())

/-- The ideal is locally cut out by relative coordinates.
Ambient smoothness required only on the support. -/
structure SmoothIdeal (f : X ⟶ S) (I : X.IdealSheafData) : Prop where
  fg : I.FG
  coord : ∀ x ∈ I.support, ∃ (ι : Type u) (_ : FinitePi46 ι) (z : ι → X.Os x),
    f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z)

variable {I : X.IdealSheafData}

lemma SmoothIdeal.smoothAt (h : f.SmoothIdeal I) (hx : x ∈ I.support) :
    f.SmoothAt x := by
  obtain ⟨_,_,_,hc,-⟩ := h.coord x hx
  exact hc.smoothAt

variable {Y T : Scheme.{u}}

lemma SmoothIdeal.precomp (h : f.SmoothIdeal I) (g : Y ⟶ X) [Smooth g] :
    (g ≫ f).SmoothIdeal (I.comap g) where
  fg := h.fg.comap g
  coord y hy := by
    rw [support_comap] at hy
    obtain ⟨ι,_,z,hc,e⟩ := h.coord (g y) hy
    exact ⟨ι,‹_›,_,hc.precomp (g.smoothAt y),by
      rw [stalk_comap, e, Ideal.map_span, ← Set.range_comp]⟩

lemma SmoothIdeal.postcomp (h : f.SmoothIdeal I) (g : S ⟶ T) [Smooth g] :
    (f ≫ g).SmoothIdeal I where
  fg := h.fg
  coord x hx := by
    obtain ⟨ι,_,z,hc,e⟩ := h.coord x hx
    exact ⟨ι,‹_›,z,hc.postcomp (g.smoothAt _),e⟩

lemma SmoothIdeal.baseChange (h : f.SmoothIdeal I) {g : Y ⟶ T}
    {i : Y ⟶ X} {j : T ⟶ S} (sq : IsPullback i g f j) :
    g.SmoothIdeal (I.comap i) where
  fg := h.fg.comap i
  coord y hy := by
    rw [support_comap] at hy
    obtain ⟨ι,_,z,hc,e⟩ := h.coord (i y) hy
    exact ⟨ι,‹_›,_,hc.baseChange sq,by
      rw [stalk_comap, e, Ideal.map_span, ← Set.range_comp]⟩

lemma Coord.smoothIdeal_coord {ι : Type*} [FinitePi46 ι] {z : ι → X.Os x}
    (h : f.Coord x z) (e : I.stalk x = Ideal.span (Set.range z)) :
    ∃ (ι : Type u) (_ : FinitePi46 ι) (z : ι → X.Os x),
      f.Coord x z ∧ I.stalk x = Ideal.span (Set.range z) := by
  let b := (equivShrink.{u} ι).symm
  exact ⟨_,Finite.of_injective _ b.injective,z ∘ b,h.reindex b,by
    rw [Set.range_comp, b.surjective.range_eq, Set.image_univ, e]⟩

end AlgebraicGeometry.Scheme.Hom

end
end
end
