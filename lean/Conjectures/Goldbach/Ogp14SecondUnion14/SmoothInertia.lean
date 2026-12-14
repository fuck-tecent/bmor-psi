import Conjectures.Goldbach.Ogp14SecondUnion14.Node

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} {ell : ℕ} [hp : Fact ell.Prime]

lemma inertial_rho (emb : EmbP prime) (elem : GQp prime.val) (mem : elem ∈ inertia prime.val)
    (val : qbar) (hv : ‖emb val‖ ≤ 1) : rho emb (resQ emb elem val) = rho emb val := by
  rw [← mem_inertia.mp mem (rho emb val)]
  unfold rho
  change IsLocalRing.residue _ _ = IsLocalRing.residue _ (elem • smallLift emb val)
  congr 1
  apply lift_unique
  rw [coe_action,lift_eq emb hv,resQ_apply]
  rfl

lemma smooth_injective (emb : EmbP prime) (away : prime.val ≠ ell)
    (pt : (locCurve emb).toAffine.nonsingularReduction (locVal prime))
    (tors : ell • pt.val = 0)
    (vanish : (locCurve emb).toAffine.nonsingularReductionHom (locVal prime) pt = 0) : pt.val = 0 := by
  have unit : IsUnit (ell : locIntegers prime) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
    change (ell : ResP prime) ≠ 0
    exact fun eq => away ((Nat.prime_dvd_prime_iff_eq prime.property hp.out).mp
      ((CharP.cast_eq_zero_iff (ResP prime) prime.val ell).mp eq))
  rcases (nonsingularReductionHom_eq_zero_iff _ _).mp vanish with zero | large
  · exact zero
  generalize pt.val = val at tors large ⊢
  cases val with
  | zero => rfl
  | some absc ord good =>
    rw [Point.xCoord_some] at large
    exact (large.not_ge (torsion_integral (locVal prime) ell unit good tors)).elim

lemma smooth_equal (emb : EmbP prime) (away : prime.val ≠ ell)
    {absc ord otherX otherY : qbar} (good : geometric.Nonsingular absc ord)
    (other : geometric.Nonsingular otherX otherY)
    (same : ell • Point.some absc ord good = ell • Point.some otherX otherY other)
    (small : ‖emb absc‖ ≤ 1) (small' : ‖emb otherX‖ ≤ 1)
    (fst : rho emb absc = rho emb otherX) (snd : rho emb ord = rho emb otherY)
    (mem : Point.some absc ord good ∈ smooth emb) : Point.some absc ord good = Point.some otherX otherY other := by
  have hx : locVal prime (emb absc) ≤ 1 := NNReal.coe_le_coe.mp small
  have hx' : locVal prime (emb otherX) ≤ 1 := NNReal.coe_le_coe.mp small'
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  have lift' : (locCurve emb).toAffine.Nonsingular (emb otherX) (emb otherY) :=
    (geometric.map_nonsingular emb.injective otherX otherY).mpr other
  change Point.mapAlong emb emb.injective (Point.some absc ord good) ∈
    (locCurve emb).toAffine.nonsingularReduction (locVal prime) at mem
  rw [Point.mapAlong_some] at mem
  have red := (some_mem_nonsingularReduction_iff (locVal prime) lift hx).mp mem
  have coords {val : qbar} (bound : locVal prime (emb val) ≤ 1) :
      rho emb val = IsLocalRing.residue (locIntegers prime) ⟨emb val,(Valuation.mem_valuationSubring_iff _ _).mpr bound⟩ :=
    congrArg _ (lift_unique emb rfl)
  rw [coords hx,coords hx'] at fst
  rw [coords (valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left hx),
    coords (valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift'.left hx')] at snd
  have mem' : Point.some (emb otherX) (emb otherY) lift' ∈
      (locCurve emb).toAffine.nonsingularReduction (locVal prime) := by
    rw [some_mem_nonsingularReduction_iff _ _ hx']
    erw [← fst,← snd]
    exact red
  let left : (locCurve emb).toAffine.nonsingularReduction (locVal prime) := ⟨_,mem⟩
  let right : (locCurve emb).toAffine.nonsingularReduction (locVal prime) := ⟨_,mem'⟩
  apply Point.mapAlong_injective emb emb.injective
  rw [Point.mapAlong_some,Point.mapAlong_some]
  apply sub_eq_zero.mp
  refine smooth_injective emb away (left-right) ?_ ?_
  · have eq := congrArg (locMap emb) same
    rw [map_nsmul,map_nsmul] at eq
    change ell • (left.val - right.val) = 0
    rw [smul_sub,sub_eq_zero]
    exact eq
  · rw [map_sub,sub_eq_zero]
    have red' := (some_mem_nonsingularReduction_iff (locVal prime) lift' hx').mp mem'
    exact (nonsingularReductionHom_some_of_valuation_le_one (locVal prime) lift hx red).trans
      ((Point.some.injEq .. |>.mpr ⟨fst,snd⟩).trans
        (nonsingularReductionHom_some_of_valuation_le_one (locVal prime) lift' hx' red').symm)

theorem smooth_fixed (emb : EmbP prime) (away : prime.val ≠ ell) (elem : GQp prime.val)
    (mem : elem ∈ inertia prime.val) (pt : geometric.Point) (smoothPt : pt ∈ smooth emb)
    (tors : ell • pt = 0) : galoisAct (resQ emb elem) pt = pt := by
  cases pt with
  | zero => exact map_zero _
  | some absc ord good =>
    have unit : IsUnit (ell : locIntegers prime) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_natCast]
      change (ell : ResP prime) ≠ 0
      exact fun eq => away ((Nat.prime_dvd_prime_iff_eq prime.property hp.out).mp
        ((CharP.cast_eq_zero_iff (ResP prime) prime.val ell).mp eq))
    have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
      (geometric.map_nonsingular emb.injective absc ord).mpr good
    have eq := congrArg (locMap emb) tors
    rw [map_nsmul,map_zero] at eq
    have hx := torsion_integral (locVal prime) ell unit lift eq
    have hy := valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left hx
    have same : ell • galoisAct (resQ emb elem) (Point.some absc ord good) = 0 := by
      rw [← map_nsmul,tors,map_zero]
    rw [galoisAct,Point.mapEquiv_apply,Point.map_some] at same ⊢
    have small : ‖emb absc‖ ≤ 1 := NNReal.coe_le_coe.mpr hx
    symm
    exact smooth_equal emb away good _ (tors.trans same.symm) small
      (by change ‖emb (resQ emb elem absc)‖ ≤ 1; rwa [resQ_apply,norm_gqp_apply]) (inertial_rho emb elem mem _ small).symm
      (inertial_rho emb elem mem _ (NNReal.coe_le_coe.mpr hy)).symm smoothPt

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
