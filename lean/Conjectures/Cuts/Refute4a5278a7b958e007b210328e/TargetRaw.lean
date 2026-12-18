import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open MeasureTheory Set
noncomputable section
namespace Shift18

private theorem outside_center {K j : ℕ} (hj : j ∈ Finset.Icc 1 (K-2))
    {x : ℝ} (hx : x ∉ Icc (base K) (base K+a*K)) : g (x-center K j) = 0 := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast h1
  have hj2 : (j:ℝ)+2 ≤ K := by exact_mod_cast (show j+2 ≤ K by omega)
  apply g_zero
  unfold center
  by_contra! h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  exact hx ⟨by nlinarith [a_pos], by nlinarith [a_pos]⟩

theorem target_raw (K j : ℕ) (hj : j ∈ Finset.Icc 1 (K-2)) (d s : ℝ) :
    let U := fun y : ℝ => e (s*y)*F K ((y:ℂ)-(d:ℂ))
    let c := center K j
    (∫ y in Set.Icc (base K) (base K+a*K), g (y-c)*‖U y‖^2) = M (rho K) (c-d) ∧
    ‖∫ y in Set.Icc (base K) (base K+a*K), (g (y-c):ℂ)*(U y)^2‖ = ‖raw K (c-d) s‖ := by
  intro U c
  have hs (x : ℝ) : U (x+d) = e (s*d) * (e (s*x)*F K x) := by
    unfold U
    rw [Complex.ofReal_add, add_sub_cancel_right, ← mul_assoc]
    congr 1
    unfold e
    rw [← Complex.exp_add]
    push_cast
    congr 1
    ring
  constructor
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [c, outside_center hj hx]), ← integral_add_right_eq_self _ d]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp [hs, e_norm, rho, show x+d-c = x-(c-d) by ring]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [c, outside_center hj hx]), ← integral_add_right_eq_self _ d]
    have ht : (∫ x, (g (x+d-c):ℂ)*(U (x+d))^2) = (e (s*d))^2 * raw K (c-d) s := by
      unfold raw
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      simp only [hs, show x+d-c = x-(c-d) by ring]
      ring
    rw [ht, norm_mul, norm_pow, e_norm, one_pow, one_mul]

end Shift18
