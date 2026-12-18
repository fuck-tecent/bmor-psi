import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegralSectionFiniteness.Geo_Proj_AppLE
import Mathlib.AlgebraicGeometry.AffineSpace
/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-/


section
open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

local instance chartGradedAlgebra {ι R : Type} [CommSemiring R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule ι R) := MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization

variable {ι : Type}

theorem x_mem (i : ι) : X i ∈ MvPolynomial.homogeneousSubmodule ι ℤ 1 := isHomogeneous_X _ _

 

theorem hom_eval_scale {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d)
    (f g : MvPolynomial σ R →+* S)
    (t : S) (hC : ∀ r, f (C r) = g (C r))
    (hX : ∀ i, f (X i) = t * g (X i)) :
    f p = t ^ d * g p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [monomial_eq, map_mul, map_mul, hC]
  simp only [Finsupp.prod, map_prod, map_pow, hX, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hp (mem_support_iff.mp he)]
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one]
  rw [mul_left_comm]

section
variable (i j : ι)

def frac (i j : ι) : Away (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) :=
  HomogeneousLocalization.mk ⟨1, ⟨X j, x_mem j⟩, ⟨X i, x_mem i⟩, Submonoid.mem_powers _⟩

private lemma val_frac : (frac i j).val =
    IsLocalization.mk' _ (X j) (⟨X i, Submonoid.mem_powers _⟩ :
      Submonoid.powers (X i : MvPolynomial ι ℤ)) := by
  rw [frac, val_mk, Localization.mk_eq_mk']

private lemma frac_self : frac i i = 1 := by
  apply val_injective
  rw [val_frac, val_one]
  exact IsLocalization.mk'_self _ _


def into : MvPolynomial {j : ι // j ≠ i} ℤ →+* Away (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) :=
  eval₂Hom (Int.castRingHom _) (fun j ↦ frac i j)

lemma into_X (j : {j : ι // j ≠ i}) :
    into i (X j) = frac i j :=
  eval₂_X _ _ _

theorem bijective_into : Function.Bijective (into i) := by
  classical
  let f : MvPolynomial ι ℤ →+* MvPolynomial {j : ι // j ≠ i} ℤ := eval₂Hom (Int.castRingHom _)
    (fun j ↦ if h : j = i then 1 else X ⟨j, h⟩)
  have fi : f (X i) = 1 := by simp [f]
  have fj (j : {j : ι // j ≠ i}) : f (X j.val) = X j := by simp [f, j.property]
  let D := Away (MvPolynomial.homogeneousSubmodule ι ℤ) (X i)
  let L := Localization (Submonoid.powers (X i : MvPolynomial ι ℤ))
  have hf : IsUnit (f (X i)) := fi.symm ▸ isUnit_one
  constructor
  · let g : D →+* MvPolynomial {j : ι // j ≠ i} ℤ := (IsLocalization.Away.lift _ hf).comp (algebraMap D L)
    suffices h : g.comp (into i) = RingHom.id (MvPolynomial {j : ι // j ≠ i} ℤ) from
      Function.LeftInverse.injective (f := into i) (g := g) (RingHom.congr_fun h)
    apply ringHom_ext'
    · exact RingHom.ext_int _ _
    · intro j
      change IsLocalization.Away.lift _ hf ((into i (X j)).val) = X j
      rw [into_X, val_frac]
      rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
      change _ = f (X i) * _
      rw [fj, fi, one_mul]
  · intro z
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (MvPolynomial.homogeneousSubmodule ι ℤ) (x_mem i) z
    use f p
    symm
    apply val_injective
    rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
    have hp' : p.IsHomogeneous n := by
      rw [smul_eq_mul, mul_one] at hp
      exact hp
    let g := (algebraMap D L).comp ((into i).comp f)
    change algebraMap (MvPolynomial ι ℤ) L p = g p * algebraMap (MvPolynomial ι ℤ) L (X i ^ n)
    rw [map_pow, mul_comm]
    apply hom_eval_scale hp'
    · exact RingHom.congr_fun (RingHom.ext_int ((algebraMap (MvPolynomial ι ℤ) L).comp C) (g.comp C))
    · intro k
      change _ = _ * (into i (f (X k))).val
      by_cases h : k = i
      · rw [h, fi, map_one, val_one, mul_one]
      rw [fj ⟨k, h⟩, into_X, val_frac, mul_comm]
      exact (IsLocalization.mk'_spec _ _ _).symm

end


structure Atlas (σ : Type) (S : Scheme.{0}) where
  U : σ → S.Opens
  r : (i : σ) → σ → Γ(S, U i)
  iso : ∀ i : σ, MvPolynomial { j : σ // j ≠ i } ℤ ≃+* Γ(S, U i)
  cover : ⨆ i, U i = ⊤
  affine : ∀ i, IsAffineOpen (U i)
  r_self : ∀ i, r i i = 1
  iso_X : ∀ i j, iso i (X j) = r i j
  unit : ∀ i j x (hi : x ∈ U i), IsUnit (S.presheaf.germ _ x hi (r i j)) ↔ x ∈ U j
  cocycle : ∀ i j k x (hi : x ∈ U i) (hj : x ∈ U j),
    (S.presheaf.germ _ x hi (r i j)) * (S.presheaf.germ _ x hj (r j k))
      = S.presheaf.germ _ x hi (r i k)

def sec (i j : ι) : Γ(Proj (MvPolynomial.homogeneousSubmodule ι ℤ), Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i)) :=
  Proj.awayToSection (MvPolynomial.homogeneousSubmodule ι ℤ) _ (frac i j)

theorem cover :
    ⨆ i, Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨_, x_mem i⟩) ?_
  refine top_le_iff.mp ?_
  rintro p -
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [← Int.cast_id (n := n), map_intCast]
    exact intCast_mem _ _
  | add _ _ ha hb => exact add_mem ha hb
  | mul_X _ i ha => exact mul_mem ha (Algebra.subset_adjoin ⟨i, rfl⟩)

local instance (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι ℤ)) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

private def φ (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι ℤ)) :
    ((Proj (MvPolynomial.homogeneousSubmodule ι ℤ)).presheaf.stalk x) ≃+* AtPrime (MvPolynomial.homogeneousSubmodule ι ℤ) x.asHomogeneousIdeal.toIdeal :=
  Proj.stalkIso' (MvPolynomial.homogeneousSubmodule ι ℤ) x

private theorem val_germ_sec (i j : ι) (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι ℤ))
    (h : x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i)) :
    (φ x ((Proj (MvPolynomial.homogeneousSubmodule ι ℤ)).presheaf.germ _ x h (sec i j))).val =
      IsLocalization.mk' _ (X j) (⟨X i, h⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  refine Eq.trans (congrArg val (Proj.stalkIso'_germ (MvPolynomial.homogeneousSubmodule ι ℤ) _ x h (sec i j))) ?_
  refine Eq.trans (ProjectiveSpectrum.Proj.awayToSection_apply _ (X i) (frac i j) ⟨x, h⟩) ?_
  rw [val_frac, IsLocalization.map_mk']
  rfl

theorem germ_sec_unit (i j : ι) (x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule ι ℤ))
    (h : x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i)) :
    IsUnit ((Proj (MvPolynomial.homogeneousSubmodule ι ℤ)).presheaf.germ _ x h (sec i j)) ↔ x ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X j) := by
  rw [← isUnit_map_iff (φ x), ← isUnit_iff_isUnit_val,
    val_germ_sec, IsLocalization.AtPrime.isUnit_mk'_iff]
  rfl

def projAtlas : Atlas ι (Proj (MvPolynomial.homogeneousSubmodule ι ℤ)) where
  U i := Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i)
  r := sec
  iso i := (RingEquiv.ofBijective (into i) (bijective_into i)).trans
    ((Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) (x_mem i) Nat.one_pos).commRingCatIsoToRingEquiv)
  cover := cover
  affine i := Proj.isAffineOpen_basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) (x_mem i) Nat.one_pos
  r_self i := by rw [sec, frac_self, map_one]
  iso_X i j := congrArg (fun z ↦ Proj.awayToSection (MvPolynomial.homogeneousSubmodule ι ℤ) (X i) z) (into_X i j)
  unit := germ_sec_unit
  cocycle i j k x hi hj := by
    apply (φ x).injective
    apply val_injective
    erw [map_mul, val_mul, val_germ_sec, val_germ_sec, val_germ_sec,
        ← IsLocalization.mk'_mul, mul_comm (X j), IsLocalization.mk'_mul,
        IsLocalization.mk'_self, mul_one]

def atlas : Atlas ι (PSpace ι) :=
  (eq_proj ι).symm ▸ projAtlas

 
def chart (i : ι) : (PSpace ι).Opens :=
  atlas.U i

 
def ratio (i j : ι) : Γ(PSpace ι, chart i) :=
  atlas.r i j

 
def chartEquiv (i : ι) :
    MvPolynomial { j : ι // j ≠ i } ℤ ≃+* Γ(PSpace ι, chart i) :=
  atlas.iso i

variable (i j : ι)

theorem iSup_chart : ⨆ i : ι, chart i = ⊤ := atlas.cover

theorem exists_mem_chart (x : PSpace ι) : ∃ i, x ∈ chart i :=
  TopologicalSpace.Opens.mem_iSup.mp (by rw [iSup_chart]; exact trivial)

theorem isAffineOpen_chart : IsAffineOpen (chart i) := atlas.affine i

@[simp]
theorem ratio_self : ratio i i = 1 := atlas.r_self i

@[simp]
theorem chartEquiv_X (k : { j : ι // j ≠ i }) :
    chartEquiv i (X k) = ratio i k := atlas.iso_X i k

theorem isUnit_germ_ratio (x : PSpace ι) (hi : x ∈ chart i) :
    IsUnit ((PSpace ι).presheaf.germ _ x hi (ratio i j)) ↔ x ∈ chart j :=
  atlas.unit i j x hi

theorem germ_ratio_mul (k : ι) (x : PSpace ι) (hi : x ∈ chart i) (hj : x ∈ chart j) :
    (PSpace ι).presheaf.germ _ x hi (ratio i j) *
      (PSpace ι).presheaf.germ _ x hj (ratio j k)
    = (PSpace ι).presheaf.germ _ x hi (ratio i k) :=
  atlas.cocycle i j k x hi hj

theorem basicOpen_ratio : (PSpace ι).basicOpen (ratio i j) = chart i ⊓ chart j := by
  refine SetLike.ext fun x ↦ ?_
  constructor
  · intro h
    have hi := (PSpace ι).basicOpen_le _ h
    rw [Scheme.mem_basicOpen _ _ _ hi, isUnit_germ_ratio] at h
    exact ⟨hi, h⟩
  · intro h
    rw [Scheme.mem_basicOpen _ _ _ h.1, isUnit_germ_ratio]
    exact h.2

 

theorem chart_ratio_eq_proj :
    (⟨PSpace ι, chart i, ratio i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U)) =
    ⟨Proj (MvPolynomial.homogeneousSubmodule ι ℤ), Proj.basicOpen (MvPolynomial.homogeneousSubmodule ι ℤ) (X i), Proj.awayToSection (MvPolynomial.homogeneousSubmodule ι ℤ) _
      (HomogeneousLocalization.mk ⟨1, ⟨X j, isHomogeneous_X _ _⟩,
        ⟨X i, isHomogeneous_X _ _⟩, Submonoid.mem_powers _⟩)⟩ := by
  let t (S) (a : Atlas ι S) :=
    (⟨S, a.U i, a.r i j⟩ : Σ S : Scheme.{0}, Σ U : S.Opens, Γ(S, U))
  suffices ∀ (S : Scheme.{0}) (h : Proj (MvPolynomial.homogeneousSubmodule ι ℤ) = S),
      t S (h ▸ projAtlas) = t _ projAtlas from this _ (eq_proj ι).symm
  rintro _ rfl
  rfl

end AlgebraicGeometry.PSpace

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)

theorem hom_ext_chart {f g : T ⟶ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ chart i) (hg : ⊤ ≤ g ⁻¹ᵁ chart i)
    (h : ∀ j, j ≠ i → f.appLE _ ⊤ hf (ratio i j) = g.appLE _ ⊤ hg (ratio i j)) :
    f = g := by
  apply (isAffineOpen_chart i).appLE_hom_ext hf hg
  rw [← cancel_epi (chartEquiv i).toCommRingCatIso.hom]
  ext : 1
  apply ringHom_ext'
  · exact RingHom.ext_int _ _
  intro j
  change f.appLE _ _ _ (chartEquiv i (X j)) = g.appLE _ _ _ (chartEquiv i (X j))
  rw [chartEquiv_X]
  exact h _ j.2

theorem exists_hom_chart (v : { j : ι // j ≠ i } → Γ(T, ⊤)) :
    ∃ f : T ⟶ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ chart i,
    ∀ j : { j : ι // j ≠ i }, f.appLE _ ⊤ hf (ratio i j) = v j := by
  obtain ⟨f, hf, h⟩ := (isAffineOpen_chart i).exists_appLE
    ((chartEquiv i).toCommRingCatIso.inv ≫
      CommRingCat.ofHom (eval₂Hom (Int.castRingHom _) v))
  refine ⟨f, hf, fun j ↦ ?_⟩
  rw [h, ← chartEquiv_X]
  change eval₂ _ _ ((chartEquiv i).symm (chartEquiv i _)) = _
  rw [RingEquiv.symm_apply_apply, eval₂_X]

section Relative
variable (S)

 
abbrev relChart : (S ⨯ PSpace ι).Opens :=
  (prod.snd : S ⨯ PSpace ι ⟶ _) ⁻¹ᵁ chart i

 
def relRatio (j : ι) : Γ(S ⨯ PSpace ι, relChart S i) :=
  (prod.snd : S ⨯ _ ⟶ _).app _ (ratio i j)

@[simp]
theorem relRatio_self : relRatio S i i = 1 := by
  rw [relRatio, ratio_self, map_one]

theorem basicOpen_relRatio (j : ι) :
    (S ⨯ PSpace ι).basicOpen (relRatio S i j) =
      relChart S i ⊓ relChart S j := by
  rw [relRatio, ← Scheme.preimage_basicOpen, basicOpen_ratio]
  rfl

theorem exists_mem_relChart (x : ↥(S ⨯ PSpace ι)) : ∃ i, x ∈ relChart S i :=
  exists_mem_chart ((prod.snd : S ⨯ PSpace ι ⟶ _) x)

theorem iSup_relChart : ⨆ i : ι, relChart S i = ⊤ :=
  top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr (exists_mem_relChart S x)

variable {S}

theorem appLE_relRatio (f : T ⟶ S ⨯ PSpace ι) (V : T.Opens)
    (hf : V ≤ f ⁻¹ᵁ relChart S i) (j : ι) :
    f.appLE (relChart S i) V hf (relRatio S i j) =
      (f ≫ prod.snd).appLE (chart i) V hf (ratio i j) := by
  exact (ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE f prod.snd (chart i) V hf) (ratio i j)).symm

theorem hom_ext_relChart {f g : T ⟶ S ⨯ PSpace ι}
    (hf : ⊤ ≤ f ⁻¹ᵁ relChart S i) (hg : ⊤ ≤ g ⁻¹ᵁ relChart S i)
    (h₁ : f ≫ prod.fst = g ≫ prod.fst)
    (h₂ : ∀ j, j ≠ i → f.appLE _ ⊤ hf (relRatio S i j) =
        g.appLE _ ⊤ hg (relRatio S i j)) :
    f = g := by
  refine prod.hom_ext h₁ (hom_ext_chart i hf hg ?_)
  simp only [appLE_relRatio] at h₂
  exact h₂

theorem exists_hom_relChart (g : T ⟶ S) (v : { j : ι // j ≠ i } → Γ(T, ⊤)) :
    ∃ f : T ⟶ S ⨯ PSpace ι, ∃ hf : ⊤ ≤ f ⁻¹ᵁ relChart S i,
    f ≫ prod.fst = g ∧
    ∀ j : { j : ι // j ≠ i }, f.appLE _ _ hf (relRatio S i j) = v j := by
  obtain ⟨h, hh, hv⟩ := exists_hom_chart i v
  have hf : ⊤ ≤ prod.lift g h ⁻¹ᵁ relChart S i := by
    change ⊤ ≤ (prod.lift g h ≫ prod.snd) ⁻¹ᵁ chart i
    rwa [prod.lift_snd]
  refine ⟨_, hf, prod.lift_fst _ _, fun j ↦ ?_⟩
  erw [appLE_relRatio, Scheme.Hom.appLE_congr_hom (prod.lift_snd ..)]
  exact hv j

variable (S)


private def relChartMap : (relChart S i).toScheme ⟶ 𝔸({ j : ι // j ≠ i }; S) :=
  AffineSpace.homOfVector ((relChart S i).ι ≫ prod.fst)
    (fun j ↦ (relChart S i).topIso.inv (relRatio S i j))

private lemma relChartMap_over :
    relChartMap S i ≫ 𝔸({ j : ι // j ≠ i }; S) ↘ S = (relChart S i).ι ≫ prod.fst :=
  AffineSpace.homOfVector_over ..

private lemma relChartMap_coord (j : { j : ι // j ≠ i }) :
    (relChartMap S i).appTop (AffineSpace.coord S j) =
      (relChart S i).topIso.inv (relRatio S i j) :=
  AffineSpace.homOfVector_appTop_coord ..

private lemma relChartMap_iso : IsIso (relChartMap S i) := by
  refine isIso_of_yoneda_map_bijective _ fun Z ↦ ⟨?_, ?_⟩
  · intro f g h
    change f ≫ relChartMap S i = g ≫ relChartMap S i at h
    have hm (a : Z ⟶ relChart S i) : ⊤ ≤ (a ≫ (relChart S i).ι) ⁻¹ᵁ relChart S i :=
      fun x _ ↦ (a x).2
    rw [← cancel_mono (relChart S i).ι]
    apply hom_ext_relChart i (hm f) (hm g)
    · rw [Category.assoc, Category.assoc, ← relChartMap_over, ← Category.assoc,
        ← Category.assoc, h]
    · intro j hj
      have hz := congrArg (fun a ↦ Scheme.Hom.appTop a
        (AffineSpace.coord S (⟨j, hj⟩ : { j : ι // j ≠ i }))) h
      dsimp only at hz
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, CommRingCat.comp_apply, relChartMap_coord,
        (relChart S i).topIso_inv_eq_appLE, Scheme.Hom.appLE_appTop_apply,
        Scheme.Hom.appLE_appTop_apply] at hz
      exact hz
  · intro f
    obtain ⟨g, hg, h₁, h₂⟩ := exists_hom_relChart i (f ≫ 𝔸({ j : ι // j ≠ i }; S) ↘ S)
      (fun j ↦ f.appTop (AffineSpace.coord S j))
    refine ⟨(relChart S i).liftHom g hg, AffineSpace.hom_ext ?_ ?_⟩
    · rw [Category.assoc, relChartMap_over, ← Category.assoc,
        (relChart S i).liftHom_ι g hg, h₁]
    · intro j
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, relChartMap_coord,
        (relChart S i).topIso_inv_liftHom_appTop_apply, h₂ j]

 
def relChartIso : (relChart S i).toScheme ≅ 𝔸({ j : ι // j ≠ i }; S) :=
  have := relChartMap_iso S i
  asIso (relChartMap S i)

theorem relChartIso_hom_over :
    (relChartIso S i).hom ≫ 𝔸({ j : ι // j ≠ i }; S) ↘ S = (relChart S i).ι ≫ prod.fst :=
  relChartMap_over S i

theorem relChartIso_hom_coord (j : { j : ι // j ≠ i }) :
    (relChartIso S i).hom.appTop (AffineSpace.coord S j) =
      (relChart S i).topIso.inv (relRatio S i j) :=
  relChartMap_coord S i j

 
def ofAffine : 𝔸({ j : ι // j ≠ i }; S) ⟶ S ⨯ PSpace ι :=
  (relChartIso S i).inv ≫ (relChart S i).ι

instance : IsOpenImmersion (ofAffine S i) := by unfold ofAffine; infer_instance

@[simp]
theorem ofAffine_fst : ofAffine S i ≫ prod.fst = 𝔸({ j : ι // j ≠ i }; S) ↘ S := by
  rw [ofAffine, Category.assoc, ← relChartIso_hom_over, Iso.inv_hom_id_assoc]

@[simp] theorem opensRange_ofAffine : (ofAffine S i).opensRange = relChart S i := by
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (relChart S i).opensRange_ι

theorem preimage_ofAffine : ofAffine S i ⁻¹ᵁ relChart S i = ⊤ :=
  top_le_iff.mp fun x _ ↦ ((relChartIso S i).inv x).2

theorem ofAffine_ratio (j : { j : ι // j ≠ i }) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ (relChart S i).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← (relChart S i).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

theorem isAffineOpen_relChart [IsAffine S] : IsAffineOpen (relChart S i) :=
  IsAffine.of_isIso (relChartIso S i).hom

variable [IsAffine S]

 
def relChartEquiv :
    MvPolynomial { j : ι // j ≠ i } Γ(S, ⊤) ≃+* Γ(S ⨯ PSpace ι, relChart S i) :=
  ((Scheme.ΓSpecIso (.of _)).symm ≪≫
    Scheme.Γ.mapIso (AffineSpace.isoOfIsAffine { j : ι // j ≠ i } S).op ≪≫
    Scheme.Γ.mapIso (relChartIso S i).op ≪≫ (relChart S i).topIso).commRingCatIsoToRingEquiv

private lemma relChartEquiv_apply_aux (a) :
    (relChart S i).topIso.inv (relChartEquiv S i a) =
    (relChartIso S i).hom.appTop (eval₂ (𝔸({ j : ι // j ≠ i }; S) ↘ S).appTop.hom (AffineSpace.coord S) a) := by
  change (relChart S i).topIso.inv ((relChart S i).topIso.hom ((relChartIso S i).hom.appTop
    ((AffineSpace.isoOfIsAffine { j : ι // j ≠ i } S).hom.appTop
      ((Scheme.ΓSpecIso _).inv a)))) = _
  rw [Iso.hom_inv_id_apply, AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.comp_apply,
    Iso.inv_hom_id_apply]
  rfl

@[simp]
theorem relChartEquiv_X (j : { j : ι // j ≠ i }) : relChartEquiv S i (X j) = relRatio S i j := by
  apply (ConcreteCategory.bijective_of_isIso (relChart S i).topIso.inv).1
  rw [relChartEquiv_apply_aux, eval₂_X, relChartIso_hom_coord]

theorem relChartEquiv_C (x : Γ(S, ⊤)) :
    relChartEquiv S i (C x) =
    (prod.fst : S ⨯ PSpace ι ⟶ _).appLE ⊤ (relChart S i) le_top x := by
  apply (ConcreteCategory.bijective_of_isIso (relChart S i).topIso.inv).1
  erw [relChartEquiv_apply_aux, eval₂_C]
  change (relChartIso S i).hom.appTop ((𝔸({ j : ι // j ≠ i }; S) ↘ S).appTop x) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, relChartIso_hom_over,
    (relChart S i).topIso_inv_eq_appLE, ← CommRingCat.comp_apply]
  erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_top]

end Relative

section Spec

 
def relChartSpecEquiv (R : CommRingCat.{0}) (i : ι) :
    MvPolynomial {j : ι // j ≠ i} R ≃+*
      Γ(Spec R ⨯ PSpace ι, relChart (Spec R) i) :=
  (mapEquiv _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv).trans
    (relChartEquiv (Spec R) i)

@[simp] theorem relChartSpecEquiv_X (R : CommRingCat.{0}) (i : ι) (j : {j : ι // j ≠ i}) :
    relChartSpecEquiv R i (X j) = relRatio (Spec R) i j := by
  simp [relChartSpecEquiv]

theorem relChartSpecEquiv_C (R : CommRingCat.{0}) (i : ι) (x : R) :
    relChartSpecEquiv R i (C x) =
    (prod.fst : Spec R ⨯ PSpace ι ⟶ _).appLE ⊤ (relChart (Spec R) i)
      le_top ((Scheme.ΓSpecIso R).inv x) := by
  simp [relChartSpecEquiv, relChartEquiv_C]

end Spec

end AlgebraicGeometry.PSpace
