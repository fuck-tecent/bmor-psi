import Conjectures.Erdos.Ms19VojtaProductCount.Charts
import Conjectures.Erdos.Ms19VojtaProductCount.NumberFieldJacobianBound
import Conjectures.Erdos.Ms19VojtaProductCount.HeightSubfields

/-!
For every place choose the chart separately in each coordinate. A single
nonnegative cost dominating both hits in every coordinate pays the entire
penalty of every chart, regardless of the number of offending coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Product

open ManySortedModel Transfer

universe u
variable {C : Type u} {M : ManySortedModel C} [M.Basic] {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.NumberFieldTheory F]

theorem coordinate_height (x : M.ty F) :
    M.height x ≤ M.mean (M.logAbs x ⊔ M.logAbs (x - 1)) + 1 := by
  have h : 0 ≤ (M.logAbs x ⊔ M.logAbs (x - 1)) + (0 ⊔ M.logAbs (2 : M.ty F)) := by
    have e : x + -(x - 1) = 1 := by ring
    have t := M.logAbs_add_le (show x + -(x - 1) ≠ 0 by rw [e]; exact one_ne_zero)
    rwa [e, M.logAbs_one, M.logAbs_neg] at t
  have h' : M.logAbs x ⊔ 0 ≤ (M.logAbs x ⊔ M.logAbs (x - 1)) + (0 ⊔ M.logAbs (2 : M.ty F)) :=
    sup_le (le_add_of_le_of_nonneg le_sup_left le_sup_left) h
  have ht : M.height (2 : M.ty F) ≤ 1 := by
    have l := M.height_add_le (1 : M.ty F) 1
    rw [one_add_one_eq_two, M.height_one] at l
    linarith only [l, M.log_le_sub_one_of_pos zero_lt_two]
  rw [M.height_eq_mean] at ht ⊢
  refine (M.mean_mono h').trans ?_
  rw [M.mean_add, sup_comm (0 : M.Cost F)]
  exact add_le_add le_rfl ht

variable {I : Type}

theorem log_product (y : I → M.ty F) (hy : ∀ i, y i ≠ 0) (s : Finset I) :
    M.logAbs (∏ i ∈ s, y i) = ∑ i ∈ s, M.logAbs (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, M.logAbs_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      M.logAbs_mul (hy i) (Finset.prod_ne_zero_iff.mpr fun j _ => hy j), ih]

variable [Fintype I] [DecidableEq I]

theorem chart_penalty (x : I → M.ty F) (q : M.Cost F) (hq : 0 ≤ q)
    (cover : ∀ i, M.hit (x i) ≤ q ∧ M.hit (x i - 1) ≤ q) (a : I → Bool) :
    penalty (chart x a) ≤ q := by
  apply Cost.le_iff.mpr
  intro v
  rw [penalty, Cost.fold_sup_apply]
  refine (Finset.fold_max_le _).mpr ⟨Cost.le_iff.mp hq v, ?_⟩
  intro i _
  apply Cost.le_iff.mp
  unfold chart
  split
  · exact (cover i).1
  · exact (cover i).2

theorem score_le_gain {x : I → M.ty F} (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (q : M.Cost F) (hq : 0 ≤ q) (cover : ∀ i, M.hit (x i) ≤ q ∧ M.hit (x i - 1) ≤ q) :
    (∑ i, M.logAbs (x i) ⊔ M.logAbs (x i - 1)) - q ≤
      gain (fun a => ∏ i, other x a i) (chart x) := by
  classical
  refine Cost.le_iff.mpr fun v => ?_
  let a : I → Bool := fun i => decide (M.logAbs (x i) v ≤ M.logAbs (x i - 1) v)
  have he (i : I) : (M.logAbs (x i) ⊔ M.logAbs (x i - 1)) v = M.logAbs (other x a i) v := by
    rw [Cost.sup_apply, other]
    by_cases h : M.logAbs (x i) v ≤ M.logAbs (x i - 1) v
    · simp only [a, decide_eq_true h, if_true, sup_eq_right.mpr h]
    · simp only [a, decide_eq_false h, Bool.false_eq_true, if_false,
        sup_eq_left.mpr (le_of_not_ge h)]
  refine le_trans ?_ (le_gain _ _ _ a)
  rw [Cost.sub_apply, log_product _ (other_ne hx a), Cost.sum_apply, Cost.sum_apply]
  exact sub_le_sub (le_of_eq (Finset.sum_congr rfl fun i _ => he i))
    (Cost.le_iff.mp (chart_penalty x q hq cover a) v)

theorem total_le_gain {x : I → M.ty F} (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (q : M.Cost F) (hq : 0 ≤ q) (cover : ∀ i, M.hit (x i) ≤ q ∧ M.hit (x i - 1) ≤ q) :
    (∑ i, M.height (x i)) ≤ M.mean (gain (fun a => ∏ i, other x a i) (chart x)) +
        M.mean q + (Fintype.card I : M.R) := by
  have h := M.mean_mono (score_le_gain hx q hq cover)
  rw [M.mean_sub, M.mean_sum] at h
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => coordinate_height (x i))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact add_le_add (sub_le_iff_le_add.mp h) le_rfl

end OAI.NumberTheory.EffectiveVojta.Product

end
