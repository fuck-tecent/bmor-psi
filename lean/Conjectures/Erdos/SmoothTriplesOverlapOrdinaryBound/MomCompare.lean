import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomMomentDefs
import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomApprox

namespace OrdinaryPairInput
open Finset Filter Topology

private theorem compare_bounds (X : ℝ) (hx : 1 < X) (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) :
    0 ≤ S X n ∧ S X n ≤ T X n ∧ T X n ≤ Z X n + 1/2 ∧ Z X n + 1/2 ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have h := S_bounds X hx n h₁ ((Nat.cast_le.mpr h₂).trans (Nat.floor_le (by linarith)))
  refine ⟨h.1, sum_le_sum fun p _ => ?_, ?_, h.2.2⟩
  · unfold wt
    split
    · exact le_rfl
    · exact sq_nonneg _
  unfold Z T
  rw [sub_add_cancel]
  refine sum_le_sum fun p hp => le_mul_of_one_le_left (sq_nonneg _) ?_
  obtain ⟨pr,dv,nz⟩ := Nat.mem_primeFactors.mp hp
  exact_mod_cast (show 1 ≤ n.factorization p from pr.factorization_pos_of_dvd nz dv)

private theorem cmp_error (F : ℝ → ℕ → ℝ)
    (h : ∀ X : ℝ, 1 < X → ∀ n ∈ Icc 1 ⌊X⌋₊,
      0 ≤ F X n ∧ F X n ≤ 2 * (Z X n + 1/2 - S X n)) :
    Tendsto (fun X => avg X (F X)) atTop (𝓝 0) := by
  have lim := S_approx.const_mul 2
  rw [mul_zero] at lim
  refine squeeze_zero' ?_ ?_ lim
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
    exact div_nonneg (sum_nonneg fun n hn => (h X hx n hn).1) (by linarith)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  unfold avg
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun n hn => ?_) (by linarith)
  exact (h X hx n hn).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

theorem transfer_moments
    (h1 : Tendsto (fun X => avg X (T X)) atTop (nhds (1/2)))
    (h2 : Tendsto (fun X => avg X (fun n => T X n ^ 2)) atTop (nhds (7/24))) :
    Tendsto (fun X => avg X (target X)) atTop (nhds 0) ∧
    Tendsto (fun X => avg X (fun n => target X n ^ 2)) atTop (nhds (1/24)) := by
  have e₁ := cmp_error (fun X n => T X n - S X n) (by
    intro X hx n hn
    obtain ⟨_,a,b,_⟩ := compare_bounds X hx n hn
    exact ⟨sub_nonneg.mpr a, by linarith⟩)
  have e₂ := cmp_error (fun X n => T X n ^ 2 - S X n ^ 2) (by
    intro X hx n hn
    obtain ⟨s,a,b,c⟩ := compare_bounds X hx n hn
    rw [sq_sub_sq]
    constructor
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num))
  have s₁ : Tendsto (fun X => avg X (S X)) atTop (𝓝 (1/2)) := by
    have ht := h1.sub e₁
    rw [sub_zero] at ht
    refine ht.congr fun X => ?_
    simp only [avg, sum_sub_distrib]
    ring
  have s₂ : Tendsto (fun X => avg X (fun n => S X n ^ 2)) atTop (𝓝 (7/24)) := by
    have ht := h2.sub e₂
    rw [sub_zero] at ht
    refine ht.congr fun X => ?_
    simp only [avg, sum_sub_distrib]
    ring
  have hf := tendsto_nat_floor_div_atTop (R:=ℝ)
  constructor
  · have ht := s₁.sub (hf.mul_const (1/2))
    norm_num at ht
    refine ht.congr fun X => ?_
    simp only [target, avg, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.add_sub_cancel]
    ring
  · have ht := (s₂.sub s₁).add (hf.mul_const (1/4))
    rw [show (7:ℝ)/24 - 1/2 + 1*(1/4) = 1/24 by norm_num] at ht
    refine ht.congr fun X => ?_
    simp only [target, avg, show ∀ x : ℝ, (x - 1/2)^2 = x^2-x+1/4 from fun x => by ring,
      sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    ring

end OrdinaryPairInput
