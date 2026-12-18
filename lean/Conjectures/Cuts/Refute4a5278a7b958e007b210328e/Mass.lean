import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.MassElem

open Finset MeasureTheory Shift18MV74

noncomputable section
namespace Shift18

theorem mass_log {K : ℕ} (hK : 100 ≤ K) : 1 ≤ Real.log K := by
  rw [← Real.exp_le_exp, Real.exp_log (by positivity)]
  have hk' : 100 ≤ (K:ℝ) := by exact_mod_cast hK
  linarith [Real.exp_one_lt_d9]

def massConst : ℝ := 18 * Real.exp 4

theorem massConst_pos : 0 < massConst := by
  unfold massConst
  positivity

theorem weighted_mass {K : ℕ} (hK : 100 ≤ K) (u v : ℝ) (hv : |v| ≤ 2 / Real.log K)
    (c : ℕ → ℂ) (hc : ∀ n ∈ Icc 1 K, ‖c n‖ ≤ 1) :
    (∫ x in Set.Icc u (u+K),
      ‖dirichletPoly c K (((1/2-v:ℝ):ℂ)+(x:ℂ)*Complex.I)‖^2)
       ≤ massConst * K * Real.log K := by
  have hL := mass_log hK
  have hLp : 0 < Real.log K := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show u ≤ u + K by simp)]
  apply elementary_mean c K (1/2-v) u hL
  intro n hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hnK : (n:ℝ) ≤ K := by exact_mod_cast (mem_Icc.mp hn).2
  have hp : 0 < (n:ℝ) := by linarith
  calc
    _ ≤ (n:ℝ)^(-2*(1/2-v)) := mul_le_of_le_one_left
      (Real.rpow_nonneg hp.le _) (pow_le_one₀ (norm_nonneg _) (hc n hn))
    _ ≤ _ := by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_log hp, ← Real.exp_neg, ← Real.exp_add,
        Real.log_exp]
      apply Real.exp_le_exp.mpr
      have ha := Real.log_le_log hp hnK
      have hb := mul_le_mul_of_nonneg_left ((le_abs_self v).trans hv) (Real.log_nonneg hn1)
      have hd : Real.log n * (2 / Real.log K) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hLp]
        linarith
      linarith

theorem field_mean2 : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (u v : ℝ), 100 ≤ K →
    |v| ≤ 2/Real.log K → (∫ x in Set.Icc u (u+K),
      ‖F K ((x:ℂ)+Complex.I*(v:ℂ))‖^2) ≤ C*K*Real.log K := by
  refine ⟨massConst, massConst_pos, ?_⟩
  intro K u v hK hv
  have h := weighted_mass hK u v hv (fun _ => 1) (by simp)
  have he (x : ℝ) :
      F K ((x:ℂ)+Complex.I*(v:ℂ)) =
      dirichletPoly (fun _ => 1) K (((1/2-v:ℝ):ℂ) + (x:ℂ)*Complex.I) := by
    unfold F dirichletPoly
    apply sum_congr rfl
    intro n _
    rw [one_mul]
    congr 1
    push_cast
    linear_combination -(v:ℂ) * Complex.I_sq
  simp_rw [he]
  exact h

theorem field_mean : ∃ C : ℝ, 0<C ∧ ∀ (K : ℕ) (u v : ℝ), 100 ≤ K →
    |v| ≤ 1/Real.log K → (∫ x in Set.Icc u (u+K),
      ‖F K ((x:ℂ)+Complex.I*(v:ℂ))‖^2) ≤ C*K*Real.log K := by
  obtain ⟨C, hC, H⟩ := field_mean2
  refine ⟨C, hC, fun K u v hK hv => H K u v hK (hv.trans ?_)⟩
  exact div_le_div_of_nonneg_right (by norm_num) (show 0 ≤ Real.log K by linarith [mass_log hK])

end Shift18
