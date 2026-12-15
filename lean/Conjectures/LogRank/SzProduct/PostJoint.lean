import Conjectures.LogRank.SzProduct.TraceObservation

/- Conditional independence for two observations of the same random variable.
The pointwise upper bound uses log u ≤ u−1 to account for the cost of replacing
the joint output marginal by the product of the individual marginals. -/
namespace SZC.Post
open Finset Matrix
open scoped MatrixOrder
noncomputable section
variable {Y Z V D : Type} [Fintype Y] [Fintype Z] [Fintype V] [Fintype D]
  {q : Y → ℝ}

lemma chain_atom {d r u v x y t : ℝ}
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v) (ht : 0 < t)
    (he : d * r = u*x * (v*y) / t) :
    d * r * Real.log (r / t) ≤
      d * r * Real.log (x / t) + d * r * Real.log (y / t) + r * (u*v - d) := by
  by_cases hp : d * r = 0
  · simp only [hp,zero_mul,zero_add,mul_sub,show r*d = 0 from (mul_comm _ _).trans hp,
      sub_zero]
    exact mul_nonneg hr (mul_nonneg hu hv)
  have hd' := left_ne_zero_of_mul hp
  have hr' := right_ne_zero_of_mul hp
  have hxy : u*x * (v*y) ≠ 0 := by
    intro h
    rw [h,zero_div] at he
    exact hp he
  have hu' := left_ne_zero_of_mul (left_ne_zero_of_mul hxy)
  have hx' := right_ne_zero_of_mul (left_ne_zero_of_mul hxy)
  have hv' := left_ne_zero_of_mul (right_ne_zero_of_mul hxy)
  have hy' := right_ne_zero_of_mul (right_ne_zero_of_mul hxy)
  have hlog : Real.log (r/t) = Real.log (x/t) + Real.log (y/t) + Real.log (u*v/d) := by
    rw [show r/t = x/t * (y/t) * (u*v/d) by
          have h := (eq_div_iff ht.ne').mp he
          field_simp
          linarith only [h],
        Real.log_mul (mul_ne_zero (div_ne_zero hx' ht.ne') (div_ne_zero hy' ht.ne'))
          (div_ne_zero (mul_ne_zero hu' hv') hd'),
        Real.log_mul (div_ne_zero hx' ht.ne') (div_ne_zero hy' ht.ne')]
  have h0 := Real.log_le_sub_one_of_pos (div_pos
    (mul_pos (hu.lt_of_ne (Ne.symm hu')) (hv.lt_of_ne (Ne.symm hv')))
    (hd.lt_of_ne (Ne.symm hd')))
  rw [hlog,mul_add,mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left h0 (mul_nonneg hd hr)).trans_eq ?_)
  field_simp

theorem common (P : Trace.View q Z) (Q : Trace.View q V) (hq : Full q) :
    ∃ R : Trace.View q (Z × V), ∀ z v y,
      R.wt (z,v) * R.row (z,v) y =
        P.wt z * P.row z y * (Q.wt v * Q.row v y) / q y := by
  let m := fun (u : Z × V) (y : Y) =>
    P.wt u.1 * P.row u.1 y * (Q.wt u.2 * Q.row u.2 y) / q y
  let w := fun u => ∑ y, m u y
  have hm (u y) : 0 ≤ m u y := div_nonneg
    (mul_nonneg (mul_nonneg (P.law.1 _) ((P.valid _).1 _))
      (mul_nonneg (Q.law.1 _) ((Q.valid _).1 _))) (hq.1 y).le
  have hw (u) : 0 ≤ w u := sum_nonneg fun y _ => hm u y
  have ht (y : Y) : ∑ u, m u y = q y := by
    simp only [m,Fintype.sum_prod_type, ← sum_div, ← mul_sum,Q.marginal,
      ← sum_mul,P.marginal]
    field_simp [(hq.1 y).ne']
  have hsum : ∑ u, w u = 1 := by
    unfold w
    rw [sum_comm]
    simp only [ht,hq.2]
  let ρ := fun u y => if w u = 0 then q y else m u y / w u
  have hl (u) : Law (ρ u) := by
    by_cases hz : w u = 0
    · simpa only [ρ,hz,ite_true] using hq.law
    refine ⟨fun y => by simpa only [ρ,ite_eq_right hz] using div_nonneg (hm u y) (hw u),?_⟩
    simp only [ρ,ite_eq_right hz,← sum_div]
    exact div_self hz
  have hu (u y) : w u * ρ u y = m u y := by
    by_cases hz : w u = 0
    · have hp : m u y ≤ w u := single_le_sum (fun y _ => hm u y) (mem_univ y)
      rw [hz,zero_mul]
      exact (hm u y).antisymm (hp.trans_eq hz)
    simp only [ρ,ite_eq_right hz,mul_div_cancel₀ _ hz]
  have hh (y) : ∑ u, w u * ρ u y = q y := by simp only [hu,ht]
  exact ⟨⟨w,ρ,⟨hw,hsum⟩,hl,hh⟩,fun z v => hu (z,v)⟩

/-- A common refinement with no more than the sum of the information costs. -/
theorem common_info (P : Trace.View q Z) (Q : Trace.View q V) (hq : Full q) :
    ∃ R : Trace.View q (Z × V), R.info ≤ P.info + Q.info ∧
      (∀ f : Z → Y → ℝ,
        (∑ u, R.wt u * ∑ y, R.row u y * f u.1 y) = ∑ z, P.wt z * ∑ y, P.row z y * f z y) ∧
      (∀ f : V → Y → ℝ,
        (∑ u, R.wt u * ∑ y, R.row u y * f u.2 y) = ∑ v, Q.wt v * ∑ y, Q.row v y * f v y) := by
  obtain ⟨R,h⟩ := common P Q hq
  have left (f : Z → Y → ℝ) :
      (∑ u, R.wt u * ∑ y, R.row u y * f u.1 y) = ∑ z, P.wt z * ∑ y, P.row z y * f z y := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    simp only [Finset.mul_sum,← mul_assoc]
    simp only [h]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul,← sum_div,← mul_sum,Q.marginal]
    field_simp [(hq.1 y).ne']
  have right (f : V → Y → ℝ) :
      (∑ u, R.wt u * ∑ y, R.row u y * f u.2 y) = ∑ v, Q.wt v * ∑ y, Q.row v y * f v y := by
    rw [Fintype.sum_prod_type,sum_comm]
    refine sum_congr rfl fun v _ => ?_
    simp only [Finset.mul_sum,← mul_assoc]
    simp only [h]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul,← sum_div,← sum_mul,P.marginal]
    field_simp [(hq.1 y).ne']
  refine ⟨R,?_,left,right⟩
  let f := fun z y => Real.log (P.row z y / q y)
  let g := fun v y => Real.log (Q.row v y / q y)
  have err : (∑ u : Z × V, (P.wt u.1 * Q.wt u.2 - R.wt u)) = 0 := by
    rw [sum_sub_distrib,R.law.2,Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,Q.law.2,mul_one,P.law.2,sub_self]
  change (∑ u, R.wt u * KL (R.row u) q) ≤
    (∑ z, P.wt z * ∑ y, P.row z y * f z y) + (∑ v, Q.wt v * ∑ y, Q.row v y * g v y)
  rw [← left,← right,← add_zero ((∑ u, R.wt u * ∑ y, R.row u y * f u.1 y) + _),
    ← err,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have he : P.wt u.1 * Q.wt u.2 - R.wt u =
      ∑ y, R.row u y * (P.wt u.1 * Q.wt u.2 - R.wt u) := by
    rw [← sum_mul,(R.valid _).2,one_mul]
  rw [he]
  simp only [KL, Finset.mul_sum,← mul_assoc,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  exact chain_atom (R.law.1 _) ((R.valid _).1 _) (P.law.1 _) (Q.law.1 _) (hq.1 y)
    (h u.1 u.2 y)

end
end SZC.Post
