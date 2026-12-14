import Conjectures.Goldbach.Ogp14SecondUnion14.Translations
import Conjectures.Goldbach.Ogp14SecondUnion14.Frobenius
import Conjectures.Goldbach.Ogp14SecondUnion14.Saturation

open OAI.NumberTheory.Transcendence WeierstrassCurve Affine ArtinTwo Filter Topology
open AddSubgroup TauCeti.Isogeny
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

abbrev geometric := (curve.baseChange qbar).toAffine

def embedRat : curve.Point →+ geometric.Point :=
  (Point.baseChange (W' := curve) ℚ qbar).comp (Point.equivBaseChangeSelf curve).toAddMonoidHom

lemma embedRat_injective : Function.Injective embedRat :=
  (Point.map_injective (W' := curve) (Algebra.ofId ℚ qbar)).comp (Point.equivBaseChangeSelf curve).injective

def galoisAct (elem : GQ) : geometric.Point ≃+ geometric.Point := Point.mapEquiv curve elem

lemma act_one (pt : geometric.Point) : galoisAct 1 pt = pt := by
  exact DFunLike.congr_fun (Point.mapEquiv_refl curve) pt

lemma act_mul (left right : GQ) (pt : geometric.Point) :
    galoisAct (left*right) pt = galoisAct left (galoisAct right pt) :=
  DFunLike.congr_fun (Point.mapEquiv_trans curve right left) pt

lemma act_fixed (elem : GQ) (pt : curve.Point) : galoisAct elem (embedRat pt) = embedRat pt := by
  cases pt with
  | zero =>
    change galoisAct elem (embedRat 0) = embedRat 0
    rw [map_zero,map_zero]
  | some absc ord proof =>
    rw [embedRat,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Point.equivBaseChangeSelf_some,
      Point.baseChange,Point.map_some,galoisAct,Point.mapEquiv_apply,Point.map_some,Point.some.injEq]
    exact ⟨elem.commutes absc,elem.commutes ord⟩

lemma act_lc (pt : geometric.Point) (elem : GQ) :
    ∀ᶠ other in 𝓝 elem, galoisAct other pt = galoisAct elem pt := by
  cases pt with
  | zero =>
    exact Eventually.of_forall fun other => (map_zero (galoisAct other)).trans (map_zero (galoisAct elem)).symm
  | some absc ord proof =>
    filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) absc) elem,
      eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ord) elem] with other ha hb
    simp only [galoisAct,Point.mapEquiv_apply,Point.map_some,Point.some.injEq]
    exact ⟨ha,hb⟩

lemma descend_coord (val : qbar) (fixed : ∀ elem : GQ, elem val = val) :
    ∃ num : ℚ, algebraMap ℚ qbar num = val := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ qbar),
    IntermediateField.mem_fixedField_iff]
  exact fun elem _ => fixed elem

theorem descend_point (pt : geometric.Point) (fixed : ∀ elem : GQ, galoisAct elem pt = pt) :
    ∃ base : curve.Point, embedRat base = pt := by
  cases pt with
  | zero => exact ⟨0,map_zero _⟩
  | some absc ord proof =>
    simp only [galoisAct,Point.mapEquiv_apply,Point.map_some,Point.some.injEq] at fixed
    obtain ⟨first,rfl⟩ := descend_coord absc fun elem => (fixed elem).1
    obtain ⟨last,rfl⟩ := descend_coord ord fun elem => (fixed elem).2
    have nonsing := (curve.map_nonsingular (algebraMap ℚ qbar).injective first last).mp proof
    refine ⟨Point.some _ _ nonsing,?_⟩
    rw [embedRat,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,Point.equivBaseChangeSelf_some,
      Point.baseChange,Point.map_some]
    rfl

lemma point_divisible (num : ℕ) (nz : num ≠ 0) (pt : geometric.Point) :
    ∃ lift : geometric.Point, num • lift = pt := by
  have ne : (num : Hom geometric geometric) ≠ 0 := Nat.cast_ne_zero.mpr nz
  obtain ⟨lift,eq⟩ := Hom.pointMap_surjective ne pt
  refine ⟨lift,?_⟩
  rw [← nsmul_one,Hom.nsmul_pointMap] at eq
  change num • (Hom.id geometric).pointMap lift = pt at eq
  rwa [Hom.id_pointMap] at eq

abbrev torsionSpace (ell : ℕ) := torsionBy geometric.Point (ell : ℤ)

variable {ell : ℕ} [Fact ell.Prime]

def basisEquiv (ell : ℕ) [Fact ell.Prime] : Vec ell ≃+ torsionSpace ell :=
  (WeierstrassCurve.nonempty_basis_torsionBy geometric ell (Nat.cast_ne_zero.mpr
    (Fact.out : ell.Prime).ne_zero)).some.equivFun.symm.toAddEquiv

def torsionPoint (ell : ℕ) [Fact ell.Prime] : Vec ell →+ geometric.Point :=
  (torsionSpace ell).subtype.comp (basisEquiv ell).toAddMonoidHom

lemma torsion_inj : Function.Injective (torsionPoint ell) :=
  Subtype.val_injective.comp (basisEquiv ell).injective

lemma torsion_zero (vec : Vec ell) : ell • torsionPoint ell vec = 0 :=
  torsionBy.nsmul_iff.mp (basisEquiv ell vec).property

lemma torsion_all (pt : geometric.Point) (zero : ell • pt = 0) : ∃ vec, torsionPoint ell vec = pt := by
  obtain ⟨vec,he⟩ := (basisEquiv ell).surjective ⟨pt,torsionBy.nsmul_iff.mpr zero⟩
  exact ⟨vec,congrArg Subtype.val he⟩

lemma matrix_exists (ell : ℕ) [Fact ell.Prime] (elem : GQ) :
    ∃ mat : GLQ ell, ∀ vec, torsionPoint ell (mat.val.mulVec vec) = galoisAct elem (torsionPoint ell vec) := by
  let acting := (basisEquiv ell).trans (((galoisAct elem).torsionByCongr (ell : ℤ)).trans
    (basisEquiv ell).symm)
  let lin := acting.toAddMonoidHom.toZModLinearMap ell
  let inv := acting.symm.toAddMonoidHom.toZModLinearMap ell
  have hl : lin.comp inv = LinearMap.id := LinearMap.ext fun vec => acting.apply_symm_apply vec
  have hr : inv.comp lin = LinearMap.id := LinearMap.ext fun vec => acting.symm_apply_apply vec
  let mat : GLQ ell := ⟨LinearMap.toMatrix' lin,LinearMap.toMatrix' inv,
    by rw [← LinearMap.toMatrix'_comp,hl,LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp,hr,LinearMap.toMatrix'_id]⟩
  refine ⟨mat,fun vec => ?_⟩
  have eq : mat.val.mulVec vec = acting vec := LinearMap.toMatrix'_mulVec lin vec
  rw [eq]
  change ((basisEquiv ell ((basisEquiv ell).symm _)).val) = _
  rw [AddEquiv.apply_symm_apply]
  rfl

def linearRep (ell : ℕ) [Fact ell.Prime] : GQ →* GLQ ell where
  toFun elem := (matrix_exists ell elem).choose
  map_one' := by
    apply Units.ext
    apply Matrix.mulVec_injective
    funext vec
    apply torsion_inj
    rw [(matrix_exists ell 1).choose_spec,act_one,Units.val_one,Matrix.one_mulVec]
  map_mul' left right := by
    apply Units.ext
    apply Matrix.mulVec_injective
    funext vec
    apply torsion_inj
    rw [Units.val_mul,← Matrix.mulVec_mulVec,(matrix_exists ell left).choose_spec,
      (matrix_exists ell right).choose_spec,(matrix_exists ell (left*right)).choose_spec,act_mul]

lemma linear_spec (elem : GQ) (vec : Vec ell) :
    torsionPoint ell ((linearRep ell elem).val.mulVec vec) = galoisAct elem (torsionPoint ell vec) :=
  (matrix_exists ell elem).choose_spec vec

theorem linear_lc (ell : ℕ) [Fact ell.Prime] : IsLocallyConstant (linearRep ell) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro elem
  have ev : ∀ᶠ other in 𝓝 elem, ∀ vec, galoisAct other (torsionPoint ell vec) =
      galoisAct elem (torsionPoint ell vec) := eventually_all.mpr fun _ => act_lc _ _
  filter_upwards [ev] with other eq
  exact Units.ext (Matrix.mulVec_injective (funext fun vec => torsion_inj
    ((linear_spec other vec).trans ((eq vec).trans (linear_spec elem vec).symm))))

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
