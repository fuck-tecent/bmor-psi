import Conjectures.Goldbach.Ogp14SecondUnion14.SmoothInertia

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel IsUltrametricDist
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes}

lemma node_constants (bad : prime.val ∈ model.Δ.natAbs.primeFactors) :
    (2 : ResP prime) ≠ 0 ∧ (3 : ResP prime) ≠ 0 ∧ (1387 : ResP prime) ≠ 0 := by
  have coprime : Nat.Coprime model.Δ.natAbs (2 * 3 * 1387) := by rw [discriminant]; decide
  have nz : ((2 * 3 * 1387 : ℕ) : ResP prime) ≠ 0 := by
    intro zero
    have div := (CharP.cast_eq_zero_iff (ResP prime) prime.val _).mp zero
    exact prime.property.not_dvd_one (coprime.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors bad) div)
  rw [Nat.cast_mul,Nat.cast_mul] at nz
  change (2 : ResP prime) * 3 * 1387 ≠ 0 at nz
  simp only [ne_eq,mul_eq_zero,not_or] at nz
  exact ⟨nz.1.1,nz.1.2,nz.2⟩

lemma ultra_sub (left right : Qpbar prime.val) : ‖left - right‖ ≤ max ‖left‖ ‖right‖ := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max _ _).trans_eq (by rw [norm_neg])

lemma node_slope_absurd {elem : GQp prime.val} (mem : elem ∈ inertia prime.val)
    {absc deriv vert grad third : Qpbar prime.val}
    (two : ‖(2 : Qpbar prime.val)‖ = 1)
    (unit : ‖grad‖ = 1)
    (bound : ‖absc - elem absc‖ ≤ ‖deriv‖)
    (close : ‖third - absc‖ < 1) (close' : ‖third - elem absc‖ < 1)
    (nonsing : deriv ≠ 0 ∨ vert ≠ 0)
    (first : grad * vert - deriv = (third - absc) * (absc - elem absc))
    (second : grad * elem vert + elem deriv = (third - elem absc) * (absc - elem absc)) : False := by
  have pos : 0 < ‖deriv‖ := by
    by_contra! le
    have zero := norm_eq_zero.mp (le_antisymm le (norm_nonneg _))
    have same := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (bound.trans le) (norm_nonneg _)))
    rw [← same,zero,sub_self,mul_zero,sub_zero] at first
    have nz : grad ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; exact one_ne_zero)
    exact (nonsing.resolve_left (not_not.mpr zero)) ((mul_eq_zero.mp first).resolve_left nz)
  have small : ‖grad * vert - deriv‖ < ‖deriv‖ := by
    rw [first,norm_mul]
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos close)
  have small' : ‖grad * elem vert + elem deriv‖ < ‖deriv‖ := by
    rw [second,norm_mul]
    exact (mul_le_mul_of_nonneg_left bound (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos close')
  have eq : ‖vert‖ ≤ ‖deriv‖ := by
    have ineq := norm_add_le_max (grad * vert - deriv) deriv
    rw [sub_add_cancel,norm_mul,unit,one_mul,max_eq_right small.le] at ineq
    exact ineq
  have inert := mem_inertia_iff_norm.mp mem (vert / deriv)
    (by rw [norm_div]; exact (div_le_one pos).mpr eq)
  have left : ‖grad * (vert / deriv) - 1‖ < 1 := by
    rw [← mul_div_assoc,div_sub_one (norm_pos_iff.mp pos),norm_div]
    exact (div_lt_one pos).mpr small
  have right : ‖grad * elem (vert / deriv) + 1‖ < 1 := by
    rw [map_div₀,← mul_div_assoc,div_add_one ((map_ne_zero elem).mpr (norm_pos_iff.mp pos)),norm_div,norm_gqp_apply]
    exact (div_lt_one pos).mpr small'
  have combined := (ultra_sub _ _).trans_lt (max_lt right left)
  have diff : ‖grad * (elem (vert / deriv) - vert / deriv)‖ < 1 := by
    rw [norm_mul,unit,one_mul]
    exact inert
  have absurd := (ultra_sub _ _).trans_lt (max_lt combined diff)
  rw [show grad * elem (vert / deriv) + 1 - (grad * (vert / deriv) - 1) -
    grad * (elem (vert / deriv) - vert / deriv) = 2 by ring,two] at absurd
  exact lt_irrefl _ absurd

lemma geo_negY (absc ord : qbar) : geometric.negY absc ord = -ord - 1 := by
  simp [negY,geometric,curve,model,WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine]

lemma geo_addX (absc other grad : qbar) : geometric.addX absc other grad = grad ^ 2 - absc - other := by
  simp [addX,geometric,curve,model,WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine]

lemma geo_nonsing {absc ord : qbar} (good : geometric.Nonsingular absc ord) :
    3 * absc ^ 2 - 1387 ≠ 0 ∨ 2 * ord + 1 ≠ 0 := by
  have diff := ((nonsingular_iff _ _).mp good).2
  simp [geometric,curve,model,WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine,← sub_eq_add_neg] at diff
  rcases diff with dx | dy
  · exact .inl (Ne.symm dx)
  · exact .inr (fun eq => dy (by linear_combination eq))

set_option maxHeartbeats 800000 in
lemma slope_identities {absc ord otherX otherY : qbar} (good : geometric.Nonsingular absc ord)
    (other : geometric.Nonsingular otherX otherY) (neq : ¬(absc = otherX ∧ ord = otherY)) :
    let grad := geometric.slope absc otherX ord (geometric.negY otherX otherY)
    let third := geometric.addX absc otherX grad
    grad * (2 * ord + 1) - (3 * absc ^ 2 - 1387) = (third - absc) * (absc - otherX) ∧
    grad * (2 * otherY + 1) + (3 * otherX ^ 2 - 1387) = (third - otherX) * (absc - otherX) := by
  dsimp only
  rw [geo_addX]
  by_cases same : absc = otherX
  · subst otherX
    have diff : ord ≠ otherY := fun eq => neq ⟨rfl,eq⟩
    have neg : ord + otherY + 1 = 0 := by
      apply (mul_eq_zero.mp (show (ord - otherY) * (ord + otherY + 1) = 0 by
        linear_combination geo_equation good - geo_equation other)).resolve_left
      exact sub_ne_zero.mpr diff
    have ne : ord ≠ geometric.negY absc (geometric.negY absc otherY) := by
      rwa [geo_negY,geo_negY,show -(-otherY - 1) - 1 = otherY by ring]
    rw [slope_of_Y_ne rfl ne,sub_self,mul_zero,geo_negY]
    have denominator : ord - (-ord - 1) ≠ 0 := sub_ne_zero.mpr (fun eq => diff (by linear_combination eq - neg))
    have first : geometric.a₁ = 0 := by simp [geometric,curve,model,toAffine,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    have second : geometric.a₂ = 0 := by simp [geometric,curve,model,toAffine,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    have fourth : geometric.a₄ = -1387 := by simp [geometric,curve,model,toAffine,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [first,second,fourth,show otherY = -ord - 1 by linear_combination neg]
    constructor <;> field_simp <;> ring
  · rw [slope_of_X_ne same,geo_negY]
    have denom := sub_ne_zero.mpr same
    constructor <;> field_simp
    · linear_combination geo_equation good - geo_equation other
    · linear_combination geo_equation other - geo_equation good

lemma residue_unit (val : locIntegers prime) (nz : IsLocalRing.residue (locIntegers prime) val ≠ 0) :
    ‖(val : Qpbar prime.val)‖ = 1 :=
  isUnit_iff_norm.mp ((IsLocalRing.residue_ne_zero_iff_isUnit val).mp nz)

lemma residue_close (emb : EmbP prime) {left right : qbar}
    (hl : ‖emb left‖ ≤ 1) (hr : ‖emb right‖ ≤ 1) (same : rho emb left = rho emb right) :
    ‖emb left - emb right‖ < 1 := by
  have zero : IsLocalRing.residue (locIntegers prime) (smallLift emb left - smallLift emb right) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact same
  simpa [lift_eq emb hl,lift_eq emb hr] using (small_residue _).mp zero

set_option maxHeartbeats 1000000 in
theorem node_difference (bad : prime.val ∈ model.Δ.natAbs.primeFactors)
    (emb : EmbP prime) (elem : GQp prime.val) (mem : elem ∈ inertia prime.val)
    (pt : geometric.Point) (sing : pt ∉ smooth emb) :
    pt - galoisAct (resQ emb elem) pt ∈ smooth emb := by
  cases pt with
  | zero => exact (sing (smooth emb).zero_mem).elim
  | some absc ord good =>
    obtain ⟨hx,_,_,_,deriv,node⟩ := nodal_coords emb good sing
    let aut := resQ emb elem
    let otherX := aut absc
    let otherY := aut ord
    have action : ∃ other : geometric.Nonsingular otherX otherY,
        galoisAct aut (Point.some absc ord good) = Point.some otherX otherY other := by
      rw [galoisAct,Point.mapEquiv_apply,Point.map_some]
      exact ⟨_,rfl⟩
    obtain ⟨other,act⟩ := action
    rw [act,sub_eq_add_neg,Point.neg_some]
    by_cases eq : absc = otherX ∧ ord = otherY
    · rw [Point.add_of_Y_eq eq.1 (by rw [geo_negY,geo_negY,eq.2]; ring)]
      exact (smooth emb).zero_mem
    have ne : ¬(absc = otherX ∧ ord = geometric.negY otherX (geometric.negY otherX otherY)) := by
      rwa [geo_negY,geo_negY,show -(-otherY - 1) - 1 = otherY by ring]
    rw [Point.add_some ne]
    by_contra thirdSing
    obtain ⟨hw,_,_,_,_,thirdNode⟩ := nodal_coords emb _ thirdSing
    let grad := geometric.slope absc otherX ord (geometric.negY otherX otherY)
    let third := geometric.addX absc otherX grad
    change ‖emb third‖ ≤ 1 at hw
    obtain ⟨two,three,coeff⟩ := node_constants bad
    have nonzero : rho emb absc ≠ 0 := by
      intro zero
      apply coeff
      rw [← deriv,zero]
      ring
    have eight : (8 : ResP prime) ≠ 0 := by
      rw [show (8 : ResP prime) = 2 ^ 3 by ring]
      exact pow_ne_zero _ two
    have same : rho emb third = rho emb absc := mul_left_cancel₀ (mul_ne_zero eight coeff) (thirdNode.trans node.symm)
    have same' : rho emb otherX = rho emb absc := inertial_rho emb elem mem absc hx
    have ex : emb otherX = elem (emb absc) := resQ_apply emb elem absc
    have ey : emb otherY = elem (emb ord) := resQ_apply emb elem ord
    have hz : ‖emb otherX‖ ≤ 1 := by rwa [ex,norm_gqp_apply]
    have numeral (num : ℕ) [num.AtLeastTwo] : ((ofNat(num) : locIntegers prime) : Qpbar prime.val) = ofNat(num) :=
      map_ofNat (locIntegers prime).subtype num
    have twoUnit : ‖(2 : Qpbar prime.val)‖ = 1 := by
      rw [← numeral 2]
      exact residue_unit _ (by rw [map_ofNat]; exact two)
    have unit : ‖emb grad‖ = 1 := by
      have nz : (IsLocalRing.residue (locIntegers prime)) (smallLift emb third + smallLift emb absc + smallLift emb otherX) ≠ 0 := by
        rw [map_add,map_add]
        change rho emb third + rho emb absc + rho emb otherX ≠ 0
        rw [same,same',show rho emb absc + rho emb absc + rho emb absc = 3 * rho emb absc by ring]
        exact mul_ne_zero three nonzero
      have one : ‖emb third + emb absc + emb otherX‖ = 1 := by
        simpa [lift_eq emb hx,lift_eq emb hw,lift_eq emb hz] using residue_unit _ nz
      have square : third + absc + otherX = grad ^ 2 := by unfold third; rw [geo_addX]; ring
      rw [← map_add,← map_add,square,map_pow,norm_pow] at one
      nlinarith [norm_nonneg (emb grad)]
    have bound : ‖emb absc - elem (emb absc)‖ ≤ ‖3 * emb absc ^ 2 - 1387‖ := by
      have nz : IsLocalRing.residue (locIntegers prime) (3 * (smallLift emb absc + smallLift emb otherX)) ≠ 0 := by
        rw [map_mul,map_ofNat,map_add]
        change 3 * (rho emb absc + rho emb otherX) ≠ 0
        rw [same',← two_mul]
        exact mul_ne_zero three (mul_ne_zero two nonzero)
      have one : ‖3 * (emb absc + elem (emb absc))‖ = 1 := by
        rw [← ex]
        simpa [numeral,lift_eq emb hx,lift_eq emb hz] using residue_unit _ nz
      have le := ultra_sub (3 * emb absc ^ 2 - 1387) (elem (3 * emb absc ^ 2 - 1387))
      rw [norm_gqp_apply,max_self,map_sub,map_mul,map_ofNat,map_pow,map_ofNat,
        show 3 * emb absc ^ 2 - 1387 - (3 * elem (emb absc) ^ 2 - 1387) =
          3 * (emb absc + elem (emb absc)) * (emb absc - elem (emb absc)) by ring,
        norm_mul,one,one_mul] at le
      exact le
    obtain ⟨first,second⟩ := slope_identities good other eq
    refine node_slope_absurd (vert := 2 * emb ord + 1) mem twoUnit unit bound
      (residue_close emb hw hx same) ?_ ?_ ?_ ?_
    · rw [← ex]
      exact residue_close emb hw hz (same.trans same'.symm)
    · rcases geo_nonsing good with dx | dy
      · left
        simpa only [map_sub,map_mul,map_pow,map_ofNat] using (map_ne_zero emb).mpr dx
      · right
        simpa only [map_add,map_mul,map_one,map_ofNat] using (map_ne_zero emb).mpr dy
    · rw [← ex]
      simpa only [map_mul,map_sub,map_add,map_ofNat,map_one,map_pow] using congrArg emb first
    · rw [map_add,map_mul,map_ofNat,map_one,map_sub,map_mul,map_pow,map_ofNat,map_ofNat,← ex,← ey]
      simpa only [map_mul,map_sub,map_add,map_ofNat,map_one,map_pow] using congrArg emb second

open ArtinTwo

variable {ell : ℕ} [Fact ell.Prime]

theorem bad_fixed_vector (away : prime.val ≠ ell) (bad : prime.val ∈ model.Δ.natAbs.primeFactors) :
    InertiaVector ell prime := by
  intro emb elem mem
  obtain ⟨vec,ne⟩ := exists_ne (0 : Vec ell)
  let mat := linearRep ell (resQ emb elem)
  by_cases fixed : mat.val.mulVec vec = vec
  · exact ⟨vec,ne,fixed⟩
  have sing : torsionPoint ell vec ∉ smooth emb := by
    intro sm
    apply fixed
    apply torsion_inj
    rw [show mat = linearRep ell (resQ emb elem) from rfl,linear_spec]
    exact smooth_fixed emb away elem mem _ sm (torsion_zero vec)
  refine ⟨vec - mat.val.mulVec vec,sub_ne_zero.mpr (Ne.symm fixed),?_⟩
  apply torsion_inj
  rw [linear_spec]
  apply smooth_fixed emb away elem mem _ _ (torsion_zero _)
  rw [map_sub,show mat = linearRep ell (resQ emb elem) from rfl,linear_spec]
  exact node_difference bad emb elem mem _ sing

def NodalTorsion (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∀ prime : Nat.Primes, prime.val ≠ ell → prime.val ∈ model.Δ.natAbs.primeFactors →
    ∃ emb : EmbP prime, ∃ vec : Vec ell, torsionPoint ell vec ∉ smooth emb

theorem bad_of_nodal (existsNode : NodalTorsion ell) : BadInertia ell := by
  intro prime away bad
  obtain ⟨emb,vec,sing⟩ := existsNode prime away bad
  refine ⟨bad_fixed_vector away bad,emb,?_⟩
  by_contra! trivialAction
  apply sing
  apply fixed_smooth
  intro elem mem
  rw [← linear_spec,trivialAction elem mem,Units.val_one,Matrix.one_mulVec]

theorem stable_smooth (emb : EmbP prime) {vec : Vec ell} {character : GQ →* (ZMod ell)ˣ}
    (act : ActsOn vec character) : torsionPoint ell vec ∈ smooth emb := by
  by_cases good : prime.val ∈ model.Δ.natAbs.primeFactors
  · by_contra sing
    apply sing
    apply fixed_smooth
    intro elem mem
    have diff := node_difference good emb elem mem _ sing
    rw [← linear_spec,act] at diff ⊢
    let scalar := (character (resQ emb elem)).val
    by_cases one : scalar = 1
    · rw [show (character (resQ emb elem)).val = 1 from one,one_smul]
    · exfalso
      apply sing
      have smul (coeff : ZMod ell) (arg : Vec ell) :
          torsionPoint ell (coeff • arg) = coeff.val • torsionPoint ell arg := by
        rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ell),ZMod.natCast_zmod_val]
      have mem' := (smooth emb).nsmul_mem diff (1 - scalar)⁻¹.val
      rw [← map_sub,← smul,show vec - (character (resQ emb elem)).val • vec = (1 - scalar) • vec by
        rw [sub_smul,one_smul],smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm one)),one_smul] at mem'
      exact mem'
  · let _ := locGood emb good
    change locMap emb (torsionPoint ell vec) ∈ (locCurve emb).toAffine.nonsingularReduction (locVal prime)
    rw [nonsingularReduction_eq_top]
    trivial

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
