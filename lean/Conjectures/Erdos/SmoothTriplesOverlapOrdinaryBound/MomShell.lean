import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.MomBasic

namespace OrdinaryPairInput
open Finset MeasureTheory

theorem shell (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) (a b K : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (_hk : 0 ≤ K)
    (hp : ∀ x : ℝ, a ≤ x → x ≤ b → ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, g d ≤ K*x) :
    ∑ d ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, g d / d ≤ K*(1+Real.log (b/a)) := by
  let c (d : ℕ) := if 1 ≤ d then g d else 0
  have ha' : 0 < a := by linarith
  have hb : 0 < b := ha'.trans_le hab
  have pos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < x := ha'.trans_le hx.1
  have hsum (x : ℝ) (h : x ∈ Set.Icc a b) :
      ∑ d ∈ Icc 0 ⌊x⌋₊, c d ≤ K*x := by
    have e : (Icc 0 ⌊x⌋₊).filter (fun d => 1 ≤ d) = Icc 1 ⌊x⌋₊ := by
      ext d
      simp only [mem_filter, mem_Icc]
      omega
    unfold c
    rw [← sum_filter, e]
    exact hp x h.1 h.2
  have hi : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc a b) := by
    rw [deriv_inv']
    exact (show ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Set.Icc a b) from
      ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (pos x hx).ne')).neg).integrableOn_Icc
  have he := sum_mul_eq_sub_sub_integral_mul (f := fun x : ℝ => x⁻¹) c ha'.le hab
    (fun x hx => (differentiableAt_id.inv (pos x hx).ne')) hi
  have hf : IntegrableOn (fun x : ℝ => -K * x⁻¹) (Set.Icc a b) :=
    (continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (pos x hx).ne'))).integrableOn_Icc
  have he' : (∫ x in Set.Ioc a b, -K*x⁻¹) ≤
      ∫ x in Set.Ioc a b, deriv (fun y : ℝ => y⁻¹) x * ∑ d ∈ Icc 0 ⌊x⌋₊, c d := by
    refine setIntegral_mono_on (hf.mono_set Set.Ioc_subset_Icc_self)
      ((integrableOn_mul_sum_Icc c ha'.le hi).mono_set Set.Ioc_subset_Icc_self)
      measurableSet_Ioc ?_
    intro x hx
    have hx' := Set.Ioc_subset_Icc_self hx
    have hx0 := pos x hx'
    rw [deriv_inv]
    calc
      _ = -(x ^ 2)⁻¹ * (K*x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonpos_left (hsum x hx') (by simp [sq_nonneg])
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha' hb] at he'
  have hb' : b⁻¹ * ∑ d ∈ Icc 0 ⌊b⌋₊, c d ≤ K := by
    rw [inv_mul_le_iff₀ hb, mul_comm b K]
    exact hsum b ⟨hab, le_rfl⟩
  have ha'' : 0 ≤ a⁻¹ * ∑ d ∈ Icc 0 ⌊a⌋₊, c d := by
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun d _ => by unfold c; split; exact hg d; exact le_rfl
  calc
    _ = ∑ d ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (d:ℝ)⁻¹ * c d := by
      refine sum_congr rfl fun d hd => ?_
      rw [show c d = g d from ite_eq_left ((Nat.zero_le _).trans_lt (mem_Ioc.mp hd).1),
        div_eq_mul_inv, mul_comm]
    _ ≤ _ := by rw [he]; linarith

end OrdinaryPairInput
