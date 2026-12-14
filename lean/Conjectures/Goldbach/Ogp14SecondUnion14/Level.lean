import Conjectures.Goldbach.Ogp14SecondUnion14.DivisionNode

open OAI.NumberTheory.Transcendence Arith Local WeierstrassCurve Affine FiniteLevel ArtinTwo
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {prime : Nat.Primes} {ell : ℕ} [hp : Fact ell.Prime]

theorem clean_of_one_place {grp : Type} [CommGroup grp] (character : GQ →* grp)
    (emb : EmbP prime) (clean : ∀ elem ∈ inertia prime.val, character (resQ emb elem) = 1) :
    CleanAt character prime := by
  intro other elem mem
  obtain ⟨aut,rfl⟩ := exists_gq_comp emb other
  rw [resQ_pre,map_mul,map_mul,map_inv,clean elem mem,mul_one,inv_mul_cancel]

def formalKernel (emb : EmbP prime) : AddSubgroup geometric.Point :=
  (((locCurve emb).toAffine.nonsingularReductionHom (locVal prime)).ker.map
    ((locCurve emb).toAffine.nonsingularReduction (locVal prime)).subtype).comap (locMap emb)

lemma formal_high (emb : EmbP prime) {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (mem : Point.some absc ord good ∈ formalKernel emb) : 1 < ‖emb absc‖ := by
  obtain ⟨pt,zero,same⟩ := mem
  change (locCurve emb).toAffine.nonsingularReductionHom (locVal prime) pt = 0 at zero
  rw [nonsingularReductionHom_eq_zero_iff] at zero
  change pt.val = Point.mapAlong emb emb.injective (Point.some absc ord good) at same
  rw [Point.mapAlong_some] at same
  rw [same,Point.xCoord_some] at zero
  exact NNReal.coe_lt_coe.mpr (zero.resolve_left (by simp [Point.zero_def]))

lemma formal_diff (emb : EmbP prime) {absc ord otherX otherY : qbar}
    (good : geometric.Nonsingular absc ord) (other : geometric.Nonsingular otherX otherY)
    (small : ‖emb absc‖ ≤ 1) (small' : ‖emb otherX‖ ≤ 1)
    (fst : rho emb absc = rho emb otherX) (snd : rho emb ord = rho emb otherY)
    (mem : Point.some absc ord good ∈ smooth emb) :
    Point.some absc ord good - Point.some otherX otherY other ∈ formalKernel emb := by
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
  refine ⟨left - right,?_,?_⟩
  · change (locCurve emb).toAffine.nonsingularReductionHom (locVal prime) (left-right) = 0
    rw [map_sub,sub_eq_zero]
    have red' := (some_mem_nonsingularReduction_iff (locVal prime) lift' hx').mp mem'
    exact (nonsingularReductionHom_some_of_valuation_le_one (locVal prime) lift hx red).trans
      ((Point.some.injEq .. |>.mpr ⟨fst,snd⟩).trans
        (nonsingularReductionHom_some_of_valuation_le_one (locVal prime) lift' hx' red').symm)
  · rw [map_sub,map_sub]
    rfl

lemma torsion_scalar (arg : Vec ell) (coeff : ZMod ell) :
    torsionPoint ell (coeff • arg) = coeff.val • torsionPoint ell arg := by
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod ell),ZMod.natCast_zmod_val]

theorem clean_at_finite (emb : EmbP prime) {vec : Vec ell} {character : GQ →* (ZMod ell)ˣ}
    (act : ActsOn vec character) {absc ord : qbar} (good : geometric.Nonsingular absc ord)
    (eq : torsionPoint ell vec = Point.some absc ord good) (small : ‖emb absc‖ ≤ 1) :
    CleanAt character prime := by
  have sm := stable_smooth emb act
  rw [eq] at sm
  have lift : (locCurve emb).toAffine.Nonsingular (emb absc) (emb ord) :=
    (geometric.map_nonsingular emb.injective absc ord).mpr good
  have hy := valuation_y_le_one_of_valuation_x_le_one (locVal prime) lift.left (NNReal.coe_le_coe.mp small)
  apply clean_of_one_place character emb
  intro elem mem
  have diff : torsionPoint ell vec - galoisAct (resQ emb elem) (torsionPoint ell vec) ∈ formalKernel emb := by
    rw [eq,galoisAct,Point.mapEquiv_apply,Point.map_some]
    exact formal_diff emb good _ small
      (by change ‖emb (resQ emb elem absc)‖ ≤ 1; rwa [resQ_apply,norm_gqp_apply])
      (inertial_rho emb elem mem _ small).symm (inertial_rho emb elem mem _ (NNReal.coe_le_coe.mpr hy)).symm sm
  rw [← linear_spec,act,← map_sub] at diff
  apply Units.ext
  let scalar := (character (resQ emb elem)).val
  change scalar = 1
  by_contra ne
  have formal := (formalKernel emb).nsmul_mem diff (1 - scalar)⁻¹.val
  rw [← torsion_scalar,show vec - (character (resQ emb elem)).val • vec = (1 - scalar) • vec by
    rw [sub_smul,one_smul],smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm ne)),one_smul,eq] at formal
  exact small.not_gt (formal_high emb good formal)

def FormalCharacter (ell : ℕ) [hp : Fact ell.Prime] : Prop :=
  ∀ emb : EmbP ⟨ell,hp.out⟩, ∀ vec : Vec ell, ∀ character, ActsOn vec character →
    ∀ absc ord : qbar, ∀ good : geometric.Nonsingular absc ord,
      torsionPoint ell vec = Point.some absc ord good → 1 < ‖emb absc‖ →
      ∀ elem ∈ inertia ell, character (resQ emb elem) = modCyc ell (resQ emb elem)

theorem level_of_formal (formal : FormalCharacter ell) : AtLevel ell := by
  intro vec nz character act
  let place : EmbP ⟨ell,hp.out⟩ := (IsAlgClosed.lift (R := ℚ) (S := qbar) (M := Qpbar ell)).toRingHom
  cases eq : torsionPoint ell vec with
  | zero => exact (nz (torsion_inj (eq.trans (map_zero _).symm))).elim
  | some absc ord good =>
    by_cases small : ‖place absc‖ ≤ 1
    · exact .inl (clean_at_finite place act good eq small)
    right
    apply clean_of_one_place _ place
    intro elem mem
    rw [MonoidHom.div_apply,MonoidHom.comp_apply,det_linear,
      formal place vec character act absc ord good eq (lt_of_not_ge small) elem mem,div_eq_one]

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
