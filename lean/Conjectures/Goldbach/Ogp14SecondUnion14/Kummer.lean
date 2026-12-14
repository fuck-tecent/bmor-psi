import Conjectures.Goldbach.Ogp14SecondUnion14.Representation

open OAI.NumberTheory.Transcendence ArtinTwo Filter Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {ell : ℕ} [Fact ell.Prime]

def divisionPoint (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) : geometric.Point :=
  (point_divisible ell (Fact.out : ell.Prime).ne_zero (embedRat pt)).choose

lemma division_spec (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) :
    ell • divisionPoint ell pt = embedRat pt :=
  (point_divisible ell (Fact.out : ell.Prime).ne_zero (embedRat pt)).choose_spec

lemma difference_exists (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) (elem : GQ) :
    ∃ vec, torsionPoint ell vec = galoisAct elem (divisionPoint ell pt) - divisionPoint ell pt := by
  apply torsion_all
  rw [smul_sub,← map_nsmul,division_spec,act_fixed,sub_self]

def difference (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) (elem : GQ) : Vec ell :=
  (difference_exists ell pt elem).choose

lemma difference_spec (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) (elem : GQ) :
    torsionPoint ell (difference ell pt elem) =
      galoisAct elem (divisionPoint ell pt) - divisionPoint ell pt :=
  (difference_exists ell pt elem).choose_spec

def affineRep (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) : GQ →* Aff ell where
  toFun elem := ⟨linearRep ell elem,fun _ => difference ell pt elem⟩
  map_one' := by
    apply aff_ext
    · exact map_one (linearRep ell)
    · change difference ell pt 1 = 0
      apply torsion_inj
      rw [difference_spec,act_one,sub_self,map_zero]
  map_mul' left right := by
    apply aff_ext
    · exact map_mul (linearRep ell) left right
    · change difference ell pt (left*right) = difference ell pt left +
        (linearRep ell left).val.mulVec (difference ell pt right)
      apply torsion_inj
      rw [map_add,linear_spec,difference_spec,difference_spec,difference_spec,map_sub,act_mul]
      abel

theorem affine_lc (ell : ℕ) [Fact ell.Prime] (pt : curve.Point) : IsLocallyConstant (affineRep ell pt) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro elem
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (linear_lc ell) elem,
    act_lc (divisionPoint ell pt) elem] with other mat vec
  refine aff_ext mat ?_
  change difference ell pt other = difference ell pt elem
  apply torsion_inj
  rw [difference_spec,difference_spec,vec]

theorem affine_moves (pt : curve.Point) (indivisible : ∀ base : curve.Point, pt ≠ ell • base) :
    Moves (affineRep ell pt) := by
  intro vec
  by_contra! fixed
  let lift := divisionPoint ell pt + torsionPoint ell vec
  have invariant (elem : GQ) : galoisAct elem lift = lift := by
    have eq := congrArg (torsionPoint ell) (fixed elem)
    change torsionPoint ell (difference ell pt elem + (linearRep ell elem).val.mulVec vec) = _ at eq
    rw [map_add,linear_spec,difference_spec] at eq
    unfold lift
    rw [map_add]
    linear_combination (norm := abel) eq
  obtain ⟨base,he⟩ := descend_point lift invariant
  apply indivisible base
  apply embedRat_injective
  rw [map_nsmul,he]
  unfold lift
  rw [smul_add,division_spec,torsion_zero,add_zero]

theorem affine_full (pt : curve.Point) (large : 5 ≤ ell) (sur : Function.Surjective (linearRep ell))
    (indivisible : ∀ base : curve.Point, pt ≠ ell • base) : Function.Surjective (affineRep ell pt) :=
  affine_surjective large sur (affine_moves pt indivisible)

theorem parameter_full {pts : Points} (hp : GivenPoints pts) :
    ∀ᶠ ell : ℕ in atTop, ∀ [Fact ell.Prime], Function.Surjective (linearRep ell) →
      ∀ param, Function.Surjective (affineRep ell (parameter pts param)) := by
  filter_upwards [parameter_indivisible hp,eventually_ge_atTop 5] with ell indivisible large
  intro fact sur param
  exact affine_full _ large sur (indivisible fact.out param)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
