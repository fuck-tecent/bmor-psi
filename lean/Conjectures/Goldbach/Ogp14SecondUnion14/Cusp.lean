import Conjectures.Goldbach.Ogp14SecondUnion14.Tame

open WeierstrassCurve Affine
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

variable {field : Type} [Field field] [DecidableEq field] {ec : WeierstrassCurve field}

def Cusp (ec : WeierstrassCurve field) : Prop :=
  ec.a₁ = 0 ∧ ec.a₂ = 0 ∧ ec.a₃ = 0 ∧ ec.a₄ = 0 ∧ ec.a₆ = 0

def cuspParam : ec.toAffine.Point → field
  | .zero => 0
  | .some absc ord _ => absc / ord

omit [DecidableEq field] in
lemma cusp_coords (cusp : Cusp ec) {absc ord : field} (good : ec.toAffine.Nonsingular absc ord) :
    ord ^ 2 = absc ^ 3 ∧ absc ≠ 0 ∧ ord ≠ 0 := by
  obtain ⟨first,second,third,fourth,sixth⟩ := cusp
  rw [nonsingular_iff,equation_iff] at good
  simp only [toAffine,first,second,third,fourth,sixth,zero_mul,mul_zero,add_zero,sub_zero] at good
  have ne : absc ≠ 0 := by
    intro zero
    have vanish := good.1
    rw [zero,zero_pow (by decide : (3 : ℕ) ≠ 0)] at vanish
    simp [zero,sq_eq_zero_iff.mp vanish] at good
  exact ⟨good.1,ne,fun zero => (pow_ne_zero 3 ne) (good.1.symm.trans (by simp [zero]))⟩

omit [DecidableEq field] in
lemma cusp_neg (cusp : Cusp ec) (absc ord : field) : ec.toAffine.negY absc ord = -ord := by
  simp [negY,toAffine,cusp.1,cusp.2.2.1]

omit [DecidableEq field] in
lemma cusp_powers {absc ord : field} (eq : ord ^ 2 = absc ^ 3) (nz : absc ≠ 0) :
    ∃ base : field, absc = base ^ 2 ∧ ord = base ^ 3 := by
  refine ⟨ord / absc,?_,?_⟩
  · field_simp
    linear_combination -eq
  · field_simp
    linear_combination -ord * eq

set_option maxHeartbeats 800000 in
lemma cusp_line (cusp : Cusp ec) {leftX leftY rightX rightY : field}
    (left : ec.toAffine.Nonsingular leftX leftY) (right : ec.toAffine.Nonsingular rightX rightY)
    (diff : ¬(leftX = rightX ∧ leftY = ec.toAffine.negY rightX rightY)) :
    let grad := ec.toAffine.slope leftX rightX leftY rightY
    let thirdX := ec.toAffine.addX leftX rightX grad
    let thirdY := ec.toAffine.addY leftX rightX leftY grad
    thirdX / thirdY = leftX / leftY + rightX / rightY := by
  obtain ⟨leq,lx,ly⟩ := cusp_coords cusp left
  obtain ⟨req,rx,ry⟩ := cusp_coords cusp right
  have good := nonsingular_add left right diff
  have ty := (cusp_coords cusp good).2.2
  obtain ⟨first,second,third,fourth,sixth⟩ := cusp
  dsimp only
  rw [div_eq_iff ty]
  simp only [addY,negAddY,negY,addX,toAffine,first,second,third,zero_mul,add_zero,sub_zero]
  by_cases same : leftX = rightX
  · subst rightX
    have ne : leftY ≠ ec.toAffine.negY leftX rightY := fun eq => diff ⟨rfl,eq⟩
    rw [slope_of_Y_ne rfl ne]
    simp only [negY,toAffine,first,second,third,fourth,zero_mul,mul_zero,add_zero,sub_zero] at ne ⊢
    have eq : leftY = rightY := (sq_eq_sq_iff_eq_or_eq_neg.mp (leq.trans req.symm)).resolve_right ne
    subst rightY
    have denom := sub_ne_zero.mpr ne
    have two : (2 : field) ≠ 0 := by
      intro zero
      apply denom
      rw [show leftY - -leftY = 2 * leftY by ring,zero,zero_mul]
    rw [show leftY - -leftY = 2 * leftY by ring]
    field_simp
    obtain ⟨param,ex,ey⟩ := cusp_powers leq lx
    rw [ex,ey]
    ring
  · rw [slope_of_X_ne same]
    have denom := sub_ne_zero.mpr same
    field_simp
    obtain ⟨param,ex,ey⟩ := cusp_powers leq lx
    obtain ⟨other,ox,oy⟩ := cusp_powers req rx
    rw [ex,ey,ox,oy]
    ring

def cuspMap (cusp : Cusp ec) : ec.toAffine.Point →+ field :=
  AddMonoidHom.mk' cuspParam (by
    intro left right
    cases left with
    | zero => rw [← Point.zero_def,zero_add]; exact (zero_add _).symm
    | some leftX leftY leftGood =>
      cases right with
      | zero => rw [← Point.zero_def,add_zero]; exact (add_zero _).symm
      | some rightX rightY rightGood =>
        by_cases opposite : leftX = rightX ∧ leftY = ec.toAffine.negY rightX rightY
        · rw [Point.add_of_Y_eq opposite.1 opposite.2]
          change 0 = leftX / leftY + rightX / rightY
          rw [opposite.1,opposite.2,cusp_neg cusp,div_neg_eq_neg_div,neg_add_cancel]
        · rw [Point.add_some opposite]
          exact cusp_line cusp leftGood rightGood opposite)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
