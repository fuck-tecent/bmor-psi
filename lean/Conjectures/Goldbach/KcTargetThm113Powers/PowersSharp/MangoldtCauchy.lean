import Conjectures.Goldbach.KcTargetThm113Powers.Sources.KcTargetThm26BilinearV2Assembly

noncomputable section
open Finset ArithmeticFunction
namespace KcThm26

/-- Weighted form of (3.2). Adapted from cauchy_scale in the upstream assembly,
using the genuine second moment of the von Mangoldt weight on q ≤ N/Y. -/
theorem cauchy_scale_mangoldt (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β c : ℕ → ℂ) (hc : ∀ q, ‖c q‖ ≤ vonMangoldt q) (Y : ℕ) (hY : 1 ≤ Y) :
    ‖∑ q ∈ Icc 1 N, c q * SY N k lam η I₁ I₂ α β Y q‖ ^ 2 ≤
      ((Real.log 4+4)*Real.log (N:ℝ)*((N:ℝ)/Y))*QY N k lam η I₁ I₂ α β Y := by
  classical
  set S := fun q => SY N k lam η I₁ I₂ α β Y q with hSdef
  set T := (Finset.Icc 1 N).filter (fun q => q * Y ≤ N) with hTdef
  have hvan : ∀ q, ¬ (q * Y ≤ N) → S q = 0 := by
    intro q hq
    simp only [hSdef, SY]
    refine Finset.sum_eq_zero (fun a ha => Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero ?_))
    intro n hn
    exfalso
    rw [Finset.mem_filter] at hn
    have haY : Y ≤ a := by
      simp only [AY, Finset.mem_filter, Finset.mem_Icc] at ha
      exact ha.1.1
    have h1 : a * q ≤ N := by rw [← hn.2]; exact Nat.sub_le _ _
    have h2 : q * Y ≤ a * q := by rw [mul_comm q Y]; exact Nat.mul_le_mul_right q haY
    exact hq (le_trans h2 h1)
  have hsplit : ∑ q ∈ Finset.Icc 1 N, c q * S q = ∑ q ∈ T, c q * S q := by
    rw [hTdef, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with h
    · rfl
    · rw [hvan q h, mul_zero]
  have hQ : QY N k lam η I₁ I₂ α β Y = ∑ q ∈ Finset.Icc 1 N, ‖S q‖ ^ 2 := rfl
  have hTsub : T ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcut : T ⊆ Icc 1 (N/Y) := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    exact mem_Icc.mpr ⟨(mem_Icc.mp h).1,(Nat.le_div_iff_mul_le hY).mpr h'⟩
  have hLM : ∑ q ∈ T, vonMangoldt q ≤ (Real.log 4+4)*(N/Y:ℕ) := by
    apply (sum_le_sum_of_subset_of_nonneg hcut (fun _ _ _ => vonMangoldt_nonneg)).trans
    simpa [Chebyshev.psi,← Icc_add_one_left_eq_Ioc] using
      Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (N/Y) : 0 ≤ ((N/Y:ℕ):ℝ))
  have hlog : 0 ≤ Real.log (N:ℝ) := Real.log_natCast_nonneg _
  have hcm : ∑ q ∈ T, ‖c q‖^2 ≤ (Real.log 4+4)*Real.log (N:ℝ)*((N:ℝ)/Y) := by
    calc _ ≤ ∑ q ∈ T, Real.log (N:ℝ)*vonMangoldt q := by
           apply sum_le_sum
           intro q hq
           obtain ⟨hq1,hqN⟩ := mem_Icc.mp (hTsub hq)
           have hMang : vonMangoldt q ≤ Real.log (N:ℝ) := vonMangoldt_le_log.trans
             (Real.log_le_log (by exact_mod_cast (show 0<q by omega) : (0:ℝ)<q) (by exact_mod_cast hqN))
           rw [sq]; exact mul_le_mul ((hc q).trans hMang) (hc q) (norm_nonneg _) hlog
         _ = Real.log (N:ℝ) * ∑ q ∈ T, vonMangoldt q := (mul_sum ..).symm
         _ ≤ Real.log (N:ℝ)*((Real.log 4+4)*((N:ℝ)/Y)) :=
           mul_le_mul_of_nonneg_left (hLM.trans (mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity))) hlog
         _ = _ := by ring
  have hn : ‖∑ q ∈ T, c q * S q‖ ≤ ∑ q ∈ T, ‖c q‖*‖S q‖ := by
    simpa only [norm_mul] using norm_sum_le T (fun q => c q*S q)
  have hsub := sum_le_sum_of_subset_of_nonneg (f := fun q => ‖S q‖^2) hTsub (fun _ _ _ => sq_nonneg _)
  rw [hsplit,hQ]
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  apply (sum_mul_sq_le_sq_mul_sq T (fun q => ‖c q‖) (fun q => ‖S q‖)).trans
  exact mul_le_mul hcm hsub (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans hcm)

end KcThm26
