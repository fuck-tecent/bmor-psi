import Conjectures.Erdos.MerelFrobeniusDegree.B08
import Mathlib.AlgebraicGeometry.AffineScheme
import Conjectures.Erdos.MerelFrobeniusDegree.B09
import Mathlib.LinearAlgebra.TensorProduct.Associator

-- Polarization.AdditiveAffineRegular
section

/-!
# Arithmetic of regular families of germs

Regularity here means local representability as a section of the trivial
line. In particular the arithmetic operations are the pointwise ones.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {U V W : X.Opens} {a b : Coeff X} {x : X}

theorem sectionAt_one_zero (x : X) : SectionAt 1 (0 : Coeff X) x := by
  refine ⟨⊤, trivial, 0, fun y hy => ?_⟩
  exact (map_zero (X.presheaf.germ ⊤ y hy).hom).trans (mul_zero _).symm

theorem sectionAt_one_add (ha : SectionAt 1 a x) (hb : SectionAt 1 b x) :
    SectionAt 1 (a + b) x := by
  obtain ⟨V, hxV, r, hr⟩ := ha
  obtain ⟨W, hxW, s, hs⟩ := hb
  let i : V ⊓ W ⟶ V := homOfLE inf_le_left
  let j : V ⊓ W ⟶ W := homOfLE inf_le_right
  refine ⟨V ⊓ W, ⟨hxV, hxW⟩, X.presheaf.map i.op r + X.presheaf.map j.op s, fun y hy => ?_⟩
  exact (map_add (X.presheaf.germ (V ⊓ W) y hy).hom _ _).trans
    ((congrArg₂ (· + ·) ((X.presheaf.germ_res_apply i y hy r).trans (hr y hy.1))
      ((X.presheaf.germ_res_apply j y hy s).trans (hs y hy.2))).trans (mul_add _ _ _).symm)

theorem sectionAt_one_sub (ha : SectionAt 1 a x) (hb : SectionAt 1 b x) :
    SectionAt 1 (a - b) x := by
  rw [sub_eq_add_neg]
  apply sectionAt_one_add ha
  obtain ⟨V, hx, r, hr⟩ := hb
  refine ⟨V, hx, -r, fun y hy => ?_⟩
  exact (map_neg (X.presheaf.germ V y hy).hom r).trans
    ((congrArg Neg.neg (hr y hy)).trans (mul_neg _ _).symm)

theorem sectionAt_one_mul (ha : SectionAt 1 a x) (hb : SectionAt 1 b x) :
    SectionAt 1 (a * b) x := by
  simpa only [one_mul] using sectionAt_mul ha hb

theorem sectionAt_one_pow (ha : SectionAt 1 a x) (n : ℕ) : SectionAt 1 (a ^ n) x := by
  simpa only [one_pow] using sectionAt_pow ha n

/-- Recover a single regular function from locally regular germs on an open. -/
theorem regular_equation (ha : ∀ y ∈ U, SectionAt 1 a y) :
    ∃ r : Γ(X, U), ∀ y : X, ∀ hy : y ∈ U, X.presheaf.germ U y hy r = a y := by
  have hu : ∀ y ∈ U, MerelFD.Seesaw.FrameAt 1 (1 : MerelFD.Seesaw.UnitField X) y := by
    intro y _
    change MerelFD.Seesaw.UnitRegularAt (1 / 1) y
    rw [div_one]
    exact MerelFD.Seesaw.unit_regular_one y
  obtain ⟨r, hr⟩ := section_equation_on_open hu ha
  refine ⟨r, fun y hy => ?_⟩
  exact (one_mul _).symm.trans (hr y hy).symm

end MerelFD.Polarization

end

-- Polarization.AdditiveAffineClear
section

/-!
# Clearing a power on an affine open

The two properties of localization used here are the fraction presentation
and the annihilation of a function whose restriction vanishes. Neither
requires the scheme to be reduced.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {U V W : X.Opens} {a b : Coeff X} {x : X}

theorem affine_regular_extend (hV : IsAffineOpen V) {p : Coeff X}
    (hp : ∀ y ∈ V, SectionAt 1 p y)
    (ha : ∀ y ∈ V, IsUnit (p y) → SectionAt 1 a y) :
    ∃ (n : ℕ) (c : Coeff X), (∀ y ∈ V, SectionAt 1 c y) ∧
      ∀ y ∈ V, IsUnit (p y) → c y = (p ^ n * a) y := by
  obtain ⟨f, hf⟩ := regular_equation hp
  have hs (y : X) (hy : y ∈ V) : y ∈ X.basicOpen f ↔ IsUnit (p y) := by
    rw [X.mem_basicOpen f y hy, hf y hy]
  obtain ⟨g, hg⟩ := regular_equation (U := X.basicOpen f)
    (fun y hy => ha y (X.basicOpen_le f hy) ((hs y (X.basicOpen_le f hy)).mp hy))
  have := hV.isLocalization_basicOpen f
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f g
  refine ⟨n, openCoeff r, fun _ hy => openCoeff_sectionAt r hy, fun y hy h => ?_⟩
  have hy' := (hs y hy).mpr h
  let φ := (X.presheaf.germ (X.basicOpen f) y hy').hom
  have he (t : Γ(X, V)) : φ (algebraMap Γ(X, V) Γ(X, X.basicOpen f) t) =
      X.presheaf.germ V y hy t :=
    X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) y hy' t
  have he' : φ g = a y := hg y hy'
  rw [openCoeff_apply r hy, ← he r, ← hr, map_mul, map_pow, he f, he', hf y hy,
    Pi.mul_apply, Pi.pow_apply, mul_comm]

theorem affine_regular_annihilate (hV : IsAffineOpen V) {p : Coeff X}
    (hp : ∀ y ∈ V, SectionAt 1 p y) (ha : ∀ y ∈ V, SectionAt 1 a y)
    (hz : ∀ y ∈ V, IsUnit (p y) → a y = 0) :
    ∃ n : ℕ, ∀ y ∈ V, (p ^ n * a) y = 0 := by
  obtain ⟨f, hf⟩ := regular_equation hp
  obtain ⟨g, hg⟩ := regular_equation ha
  have := hV.isLocalization_basicOpen f
  have he : algebraMap Γ(X, V) Γ(X, X.basicOpen f) g =
      algebraMap Γ(X, V) Γ(X, X.basicOpen f) 0 := by
    apply TopCat.Presheaf.section_ext X.sheaf (X.basicOpen f)
    intro y hy
    have hy' := X.basicOpen_le f hy
    have he' (t : Γ(X, V)) : X.presheaf.germ (X.basicOpen f) y hy
        (algebraMap Γ(X, V) Γ(X, X.basicOpen f) t) = X.presheaf.germ V y hy' t :=
      X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) y hy t
    have hunit : IsUnit (p y) := (hf y hy') ▸ (X.mem_basicOpen f y hy').mp hy
    exact ((he' g).trans ((hg y hy').trans (hz y hy' hunit))).trans
      ((he' 0).trans (map_zero (X.presheaf.germ V y hy').hom)).symm
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq f he
  refine ⟨n, fun y hy => ?_⟩
  let φ := (X.presheaf.germ V y hy).hom
  have hs := congrArg φ hn
  rw [mul_zero, map_mul, map_pow, map_zero] at hs
  rw [Pi.mul_apply, Pi.pow_apply, ← hf y hy, ← hg y hy]
  exact hs

end MerelFD.Polarization

end

-- Polarization.AdditiveAffinePower
section

/-!
# Killing an additive obstruction by a power

A solution on a basic open gives local corrections after clearing the
denominators. Another common power makes the corrected families agree on
overlaps. Both exponents exist because the affine cover is finite.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {U V W : X.Opens} {a b : Coeff X} {x : X}

variable {ι : Type*}

private theorem corrected_families [Finite ι] (V : ι → X.Opens)
    (hv : ∀ i, IsAffineOpen (V i)) (a : ι → Coeff X) (p d : Coeff X)
    (hp : ∀ i, ∀ y ∈ V i, SectionAt 1 p y)
    (hd : ∀ i, ∀ y ∈ V i, IsUnit (p y) → SectionAt 1 (d - a i) y) :
    ∃ (N : ℕ) (b : ι → Coeff X), (∀ i, ∀ y ∈ V i, SectionAt 1 (b i - p ^ N * a i) y) ∧
      ∀ i, ∀ y ∈ V i, IsUnit (p y) → b i y = (p ^ N * d) y := by
  classical
  let := Fintype.ofFinite ι
  choose n c hc he using fun i => affine_regular_extend (hv i) (hp i) (hd i)
  let N := Finset.univ.sup n
  have h (i : ι) : ∃ b : Coeff X, (∀ y ∈ V i, SectionAt 1 (b - p ^ N * a i) y) ∧
      ∀ y ∈ V i, IsUnit (p y) → b y = (p ^ N * d) y := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
      (show n i ≤ N from Finset.le_sup (Finset.mem_univ i))
    refine ⟨p ^ r * c i + p ^ N * a i, ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact fun y hy => sectionAt_one_mul (sectionAt_one_pow (hp i y hy) r) (hc i y hy)
    · intro y hy h
      rw [Pi.add_apply, Pi.mul_apply, he i y hy h]
      change (p ^ r * (p ^ n i * (d - a i)) + p ^ N * a i) y = _
      rw [← mul_assoc, ← pow_add, Nat.add_comm r, ← hr, mul_sub, sub_add_cancel]
  choose b hb hb' using h
  exact ⟨N, b, hb, hb'⟩

private theorem uniform_overlap [Finite ι] (V : ι → X.Opens)
    (hvv : ∀ i j, IsAffineOpen (V i ⊓ V j)) (p : Coeff X) (b : ι → Coeff X)
    (hp : ∀ i, ∀ y ∈ V i, SectionAt 1 p y)
    (h : ∀ i j, ∀ y ∈ V i ⊓ V j, SectionAt 1 (b i - b j) y)
    (he : ∀ i j, ∀ y ∈ V i ⊓ V j, IsUnit (p y) → b i y = b j y) :
    ∃ m : ℕ, ∀ i j, ∀ y ∈ V i ⊓ V j, (p ^ m * b i) y = (p ^ m * b j) y := by
  classical
  let := Fintype.ofFinite ι
  choose n hn using fun i j => affine_regular_annihilate (hvv i j)
    (fun y hy => hp i y hy.1) (h i j) (fun y hy hpy => sub_eq_zero.mpr (he i j y hy hpy))
  let m := Finset.univ.sup (fun ij : ι × ι => n ij.1 ij.2)
  refine ⟨m, fun i j y hy => ?_⟩
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
    (show n i j ≤ m from Finset.le_sup
      (f := fun ij : ι × ι => n ij.1 ij.2) (Finset.mem_univ (i, j)))
  rw [← sub_eq_zero, ← Pi.sub_apply, ← mul_sub, hr, Nat.add_comm, pow_add, mul_assoc,
    Pi.mul_apply, hn i j y hy, mul_zero]

/-- If an additive gluing problem has a solution where a regular function
is invertible, then some power of that function kills the obstruction. -/
theorem additive_affine_power [Finite ι] (V : ι → X.Opens)
    (hv : ∀ i, IsAffineOpen (V i)) (hvv : ∀ i j, IsAffineOpen (V i ⊓ V j))
    (a : ι → Coeff X) (h : ∀ i j, ∀ y ∈ V i ⊓ V j, SectionAt 1 (a i - a j) y)
    (p d : Coeff X) (hp : ∀ i, ∀ y ∈ V i, SectionAt 1 p y)
    (hd : ∀ i, ∀ y ∈ V i, IsUnit (p y) → SectionAt 1 (d - a i) y) :
    ∃ (N : ℕ) (b : Coeff X), ∀ i, ∀ y ∈ V i, SectionAt 1 (b - p ^ N * a i) y := by
  classical
  obtain ⟨n, u, hu, he⟩ := corrected_families V hv a p d hp hd
  have hreg (i j : ι) (y : X) (hy : y ∈ V i ⊓ V j) : SectionAt 1 (u i - u j) y := by
    have hs := sectionAt_one_add (sectionAt_one_sub (hu i y hy.1) (hu j y hy.2))
      (sectionAt_one_mul (sectionAt_one_pow (hp i y hy.1) n) (h i j y hy))
    rwa [mul_sub, sub_sub_sub_comm, sub_add_cancel] at hs
  obtain ⟨m, hm⟩ := uniform_overlap V hvv p u hp hreg fun i j y hy hpy =>
    (he i y hy.1 hpy).trans (he j y hy.2 hpy).symm
  let b : Coeff X := fun y =>
    if hy : ∃ i, y ∈ V i then (p ^ m * u hy.choose) y else 0
  have hb (i : ι) (y : X) (hy : y ∈ V i) : b y = (p ^ m * u i) y := by
    have ht : ∃ i, y ∈ V i := ⟨i, hy⟩
    unfold b
    rw [dite_eq_left ht]
    exact hm _ i y ⟨ht.choose_spec, hy⟩
  refine ⟨m + n, b, fun i y hy => ?_⟩
  apply sectionAt_congr (sectionAt_one_mul (sectionAt_one_pow (hp i y hy) m) (hu i y hy)) hy
  intro z hz
  rw [mul_sub, pow_add, mul_assoc, Pi.sub_apply, Pi.sub_apply, hb i z hz]

end MerelFD.Polarization

end

-- Polarization.AdditiveAffineIdeal
section

/-!
# The ideal of multipliers for an additive gluing problem

This ideal consists of the functions for which the multiplied gluing
problem has a solution. It contains a power of each function defining a
member of the basic open cover. Hence its stalks are unit ideals and it
contains the constant function one.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {U V W : X.Opens} {a b : Coeff X} {x : X}

private theorem openCoeff_add (f g : Γ(X, W)) :
    openCoeff (f + g) = openCoeff f + openCoeff g := by
  classical
  funext y
  by_cases hy : y ∈ W
  · rw [Pi.add_apply, openCoeff_apply _ hy, openCoeff_apply _ hy, openCoeff_apply _ hy]
    exact map_add (X.presheaf.germ W y hy).hom _ _
  · simp [openCoeff, hy]

private theorem openCoeff_mul (f g : Γ(X, W)) :
    openCoeff (f * g) = openCoeff f * openCoeff g := by
  classical
  funext y
  by_cases hy : y ∈ W
  · rw [Pi.mul_apply, openCoeff_apply _ hy, openCoeff_apply _ hy, openCoeff_apply _ hy]
    exact map_mul (X.presheaf.germ W y hy).hom _ _
  · simp [openCoeff, hy]

private def multiplierIdeal {ι : Type*} (V : ι → X.Opens) (hv : ∀ i, V i ≤ W)
    (a : ι → Coeff X) : Ideal Γ(X, W) := by
  refine ⟨⟨⟨{f | ∃ b : Coeff X, ∀ i, ∀ y ∈ V i, SectionAt 1 (b - openCoeff f * a i) y}, ?_⟩, ?_⟩, ?_⟩
  · rintro f g ⟨b, hb⟩ ⟨c, hc⟩
    refine ⟨b + c, fun i y hy => ?_⟩
    rw [openCoeff_add, add_mul, add_sub_add_comm]
    exact sectionAt_one_add (hb i y hy) (hc i y hy)
  · have hz : openCoeff (0 : Γ(X, W)) = 0 := by
      classical
      funext y
      by_cases hy : y ∈ W
      · rw [openCoeff_apply _ hy]
        exact map_zero (X.presheaf.germ W y hy).hom
      · simp [openCoeff, hy]
    refine ⟨0, fun i y hy => ?_⟩
    rw [hz, zero_mul, sub_zero]
    exact sectionAt_one_zero y
  · rintro r f ⟨b, hb⟩
    refine ⟨openCoeff r * b, fun i y hy => ?_⟩
    rw [smul_eq_mul, openCoeff_mul, mul_assoc, ← mul_sub]
    exact sectionAt_one_mul (openCoeff_sectionAt r (hv i hy)) (hb i y hy)

/-- Additive gluing modulo regular families on a finite basic open cover. -/
theorem additive_affine_basic (hW : IsAffineOpen W) {ι : Type*} [Finite ι]
    (f : ι → Γ(X, W)) (hcov : W ≤ ⨆ i, X.basicOpen (f i)) (a : ι → Coeff X)
    (h : ∀ i j, ∀ y ∈ X.basicOpen (f i) ⊓ X.basicOpen (f j), SectionAt 1 (a i - a j) y) :
    ∃ b : Coeff X, ∀ i, ∀ y ∈ X.basicOpen (f i), SectionAt 1 (b - a i) y := by
  let V (i : ι) := X.basicOpen (f i)
  have hv (i : ι) : V i ≤ W := X.basicOpen_le _
  have hvv (i j : ι) : IsAffineOpen (V i ⊓ V j) := by
    unfold V
    rw [← Scheme.basicOpen_mul]
    exact hW.basicOpen _
  let I := multiplierIdeal V hv a
  have hpow (i : ι) : ∃ n : ℕ, f i ^ n ∈ I := by
    have hp (j : ι) (y : X) (hy : y ∈ V j) : SectionAt 1 (openCoeff (f i)) y :=
      openCoeff_sectionAt _ (hv j hy)
    have hd (j : ι) (y : X) (hy : y ∈ V j) (hsy : IsUnit (openCoeff (f i) y)) :
        SectionAt 1 (a i - a j) y := by
      rw [openCoeff_apply _ (hv j hy)] at hsy
      exact h i j y ⟨(X.mem_basicOpen (f i) y (hv j hy)).mpr hsy, hy⟩
    obtain ⟨n, b, hb⟩ := additive_affine_power V (fun j => hW.basicOpen (f j)) hvv a h
      (openCoeff (f i)) (a i) hp hd
    refine ⟨n, b, fun j y hy => sectionAt_congr (hb j y hy) hy ?_⟩
    intro z hz
    rw [Pi.sub_apply, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply,
      openCoeff_apply _ (hv j hz), openCoeff_apply _ (hv j hz)]
    exact congrArg (fun c => b z - c * a j z) (map_pow (X.presheaf.germ W z (hv j hz)).hom
      (f i) n).symm
  have hone : (1 : Γ(X, W)) ∈ I := by
    apply hW.mem_ideal_iff.mpr
    intro y hy
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov hy)
    obtain ⟨n, hn⟩ := hpow i
    let φ := (X.presheaf.germ W y hy).hom
    have hs : IsUnit (φ (f i ^ n)) := by
      rw [map_pow]
      exact ((X.mem_basicOpen (f i) y hy).mp hi).pow n
    have ht : I.map φ = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hn) hs
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨b, hb⟩ := hone
  refine ⟨b, fun i y hy => sectionAt_congr (hb i y hy) hy ?_⟩
  intro z hz
  have h1 : openCoeff (1 : Γ(X, W)) z = 1 := (openCoeff_apply _ (hv i hz)).trans
    (map_one (X.presheaf.germ W z (hv i hz)).hom)
  rw [Pi.sub_apply, Pi.mul_apply, h1, one_mul, Pi.sub_apply]

end MerelFD.Polarization

end

-- Polarization.AdditiveAffine
section

/-!
# Additive gluing over an arbitrary cover of an affine open

Refine to finitely many basic opens, then use regularity of the differences
to transfer the solution back to the original cover.
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {W : X.Opens}

/-- On an affine open, families of germs agreeing modulo regular functions
come from a single family modulo regular functions. -/
theorem additive_affine (hW : IsAffineOpen W) {ι : Type*} (U : ι → X.Opens)
    (hcov : W ≤ iSup U) (a : ι → Coeff X)
    (h : ∀ i j, ∀ x ∈ W ⊓ (U i ⊓ U j), SectionAt 1 (a i - a j) x) :
    ∃ b : Coeff X, ∀ i, ∀ x ∈ W ⊓ U i, SectionAt 1 (b - a i) x := by
  have local_cover (x : W) : ∃ (i : ι) (f : Γ(X, W)),
      X.basicOpen f ≤ U i ∧ (x : X) ∈ X.basicOpen f := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov x.2)
    exact ⟨i, hW.exists_basicOpen_le (V := U i) ⟨x, hi⟩ x.2⟩
  choose idx f hsub hm using local_cover
  obtain ⟨F, hF⟩ := hW.isCompact.elim_finite_subcover
    (fun i => (X.basicOpen (f i) : Set X)) (fun i => (X.basicOpen (f i)).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hm ⟨y, hy⟩⟩)
  let g (k : F) := f k
  let j (k : F) := idx k
  have hcover : W ≤ ⨆ k, X.basicOpen (g k) := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (hF hy)
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hyi⟩
  have hover (k l : F) (y : X) (hy : y ∈ X.basicOpen (g k) ⊓ X.basicOpen (g l)) :
      SectionAt 1 (a (j k) - a (j l)) y :=
    h (j k) (j l) y ⟨X.basicOpen_le (g k) hy.1, hsub k hy.1, hsub l hy.2⟩
  obtain ⟨b, hb⟩ := additive_affine_basic hW g hcover (fun k => a (j k)) hover
  refine ⟨b, fun i y hy => ?_⟩
  obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hcover hy.1)
  have hs := sectionAt_one_add (hb k y hk) (h (j k) i y ⟨hy.1, hsub k hk, hy.2⟩)
  rwa [sub_add_sub_cancel] at hs

end MerelFD.Polarization

end

-- Polarization.CellAxes
section

namespace MerelFD.Polarization

open TensorProduct LinearMap

universe u
variable {K : Type u} [Field K] {ι κ : Type u} {A : ι → Type u} {B : κ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)]

theorem row_axis (x : (∀ i, A i) ⊗[K] (∀ j, B j)) (i : ι) (j : κ) (b : B j →ₗ[K] K) :
    TensorProduct.rid K _ (((b.comp (proj j)).lTensor _) x) i =
      TensorProduct.rid K _ (b.lTensor _ (cell x i j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [lTensor_tmul, rid_tmul, cell_tmul, lTensor_tmul, rid_tmul]
    rfl
  | add x y hx hy =>
    unfold cell at *
    simp only [map_add, Pi.add_apply, hx, hy]

theorem col_axis (x : (∀ i, A i) ⊗[K] (∀ j, B j)) (i : ι) (j : κ) (a : A i →ₗ[K] K) :
    TensorProduct.lid K _ (((a.comp (proj i)).rTensor _) x) j =
      TensorProduct.lid K _ (a.rTensor _ (cell x i j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    rw [rTensor_tmul, lid_tmul, cell_tmul, rTensor_tmul, lid_tmul]
    rfl
  | add x y hx hy =>
    unfold cell at *
    simp only [map_add, Pi.add_apply, hx, hy]

end MerelFD.Polarization

end
