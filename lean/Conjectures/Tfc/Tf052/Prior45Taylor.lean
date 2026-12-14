import Mathlib

namespace TF45
open Filter Topology

private theorem scalarLimit (m : ℝ) :
    Tendsto (fun x : ℝ => (|1+x|^m + |1-x|^m - 2) / x^2)
      (𝓝[≠] 0) (𝓝 (m*(m-1))) := by
  let f := fun x : ℝ => (1+x)^m + (1-x)^m - 2
  let g := fun x : ℝ => m * (1+x)^(m-1) - m * (1-x)^(m-1)
  have plus (x : ℝ) : HasDerivAt (fun y : ℝ => 1+y) 1 x :=
    (hasDerivAt_id' x).const_add 1
  have minus (x : ℝ) : HasDerivAt (fun y : ℝ => 1-y) (-1) x :=
    (hasDerivAt_id' x).const_sub 1
  have df (x : ℝ) (hp : 0 < 1+x) (hm : 0 < 1-x) : HasDerivAt f (g x) x := by
    convert (((plus x).rpow_const (p := m) (Or.inl hp.ne')).add
      ((minus x).rpow_const (p := m) (Or.inl hm.ne'))).sub_const 2 using 1
    dsimp [g]
    ring
  have dg : HasDerivAt g (2 * (m*(m-1))) 0 := by
    convert (((plus 0).rpow_const (p := m-1) (Or.inl (by norm_num))).const_mul m).sub
      (((minus 0).rpow_const (p := m-1) (Or.inl (by norm_num))).const_mul m) using 1
    simp only [add_zero, sub_zero, Real.one_rpow]
    ring
  have near : ∀ᶠ x : ℝ in 𝓝[≠] 0, 0 < 1+x ∧ 0 < 1-x := by
    have h : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h] with x hx
    obtain ⟨h1,h2⟩ := hx
    constructor <;> linarith
  have lim : Tendsto (fun x : ℝ => f x / x^2) (𝓝[≠] 0) (𝓝 (m*(m-1))) := by
    apply HasDerivAt.lhopital_zero_nhdsNE (f' := g) (g' := fun x => 2*x)
    · exact near.mono fun x h => df x h.1 h.2
    · exact Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_ne_zero two_ne_zero (show x ≠ 0 from hx)
    · have h0 : f 0 = 0 := by norm_num [f]
      simpa only [h0] using ((df 0 (by norm_num) (by norm_num)).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    · have h : ContinuousAt (fun x : ℝ => x^2) 0 := by fun_prop
      simpa only [zero_pow (by decide : 2 ≠ 0)] using (h.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    · have h0 : g 0 = 0 := by simp [g]
      have h := dg.tendsto_slope_zero.div_const (2 : ℝ)
      simp only [zero_add, h0, sub_zero, smul_eq_mul] at h
      rw [show 2 * (m * (m - 1)) / 2 = m * (m - 1) by ring] at h
      exact h.congr' (Eventually.of_forall fun x => by simp only [div_eq_mul_inv, mul_inv_rev]; ring)
  exact lim.congr' (near.mono fun x h => by simp [f, abs_of_pos h.1, abs_of_pos h.2])

theorem scalarTaylor {m : ℝ} (hm : 1 < m) (hu : m < 2) :
    ∃ (R : ℝ → ℝ) (C : ℝ), ContinuousAt R 0 ∧ R 0 = m*(m-1) ∧
      (∀ x, |R x| ≤ C) ∧ ∀ x, |1+x|^m + |1-x|^m - 2 = R x*x^2 := by
  let F := fun x : ℝ => |1+x|^m + |1-x|^m - 2
  let R := fun x : ℝ => if x = 0 then m*(m-1) else F x / x^2
  have R0 : R 0 = m*(m-1) := ite_eq_left rfl
  have hc : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      rw [continuousAt_iff_punctured_nhds, R0]
      exact (scalarLimit m).congr' (eventually_mem_nhdsWithin.mono fun y hy =>
        (ite_eq_right (show y ≠ 0 from hy)).symm)
    · have hm0 : 0 ≤ m := by linarith
      have hF : Continuous F := by unfold F; fun_prop
      exact (hF.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx)).congr
        ((eventually_ne_nhds hx).mono fun y hy => (ite_eq_right hy).symm)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨R, max C 10, hc.continuousAt, R0, ?_, ?_⟩
  · intro x
    by_cases hx : |x| ≤ 1
    · exact le_max_of_le_left (by simpa using hC x (abs_le.mp hx))
    have hx1 : 1 ≤ |x| := le_of_not_ge hx
    have hx0 : x ≠ 0 := abs_pos.mp (by linarith)
    have hsq : 1 ≤ x^2 := by nlinarith [sq_abs x]
    have aux (a : ℝ) (ha : |a| ≤ 1+|x|) : |a|^m ≤ 4*x^2 := by
      calc
        _ ≤ (1+|x|)^m := Real.rpow_le_rpow (abs_nonneg _) ha (by linarith)
        _ ≤ (1+|x|)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hu.le
        _ ≤ 4*x^2 := by rw [Real.rpow_two]; nlinarith [sq_abs x]
    have hp := aux (1+x) (by simpa using abs_add_le (1 : ℝ) x)
    have hn := aux (1-x) (by simpa using abs_sub (1 : ℝ) x)
    apply le_max_of_le_right
    simp only [R, ite_eq_right hx0, abs_div, abs_of_nonneg (sq_nonneg x)]
    rw [div_le_iff₀ (sq_pos_of_ne_zero hx0), abs_le]
    unfold F
    constructor <;> linarith [Real.rpow_nonneg (abs_nonneg (1+x)) m,
      Real.rpow_nonneg (abs_nonneg (1-x)) m]
  · intro x
    by_cases hx : x = 0
    · subst x
      norm_num
    · exact (div_mul_cancel₀ (F x) (pow_ne_zero 2 hx)).symm.trans
        (by simp [R, hx])

end TF45
