import Conjectures.Goldbach.R20RingRelationLatticeRank.Part120

section
namespace PrimeRelations.SignedBridge.Shortcut

open Real Finset MeasureTheory
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ComplexConjugate

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
open private anchorContribution
  continuous_anchorContribution contribution_eq_row
  signedFourierIntegral_eq_sum_contributions from Conjectures.Goldbach.R20RingRelationLatticeRank.Part094

theorem sine_le_count {p : ℕ} (hp : 0 < p) :
    (∫ α, sineIntegrand p α ∂AddCircle.haarAddCircle).re ≤ 3 * signedCount p := by
  let r := fun a : ℕ => exp (a/(p:ℝ)) * Sine.weight (a/(p:ℝ))
  let C := anchorContribution p
  have wi (a : ℕ) : r a * anchorWeight p a = vonMangoldt a * Sine.weight (a/(p:ℝ)) := by
    dsimp [r,anchorWeight]
    rw [neg_div,exp_neg]
    field_simp
  have term (α : UnitCircle) : sineIntegrand p α =
      ∑ a ∈ Icc 1 p, (r a : ℂ) * C a α := by
    simp only [sineIntegrand,sineSum,map_sum,map_mul,Complex.conj_ofReal,← fourier_neg,mul_sum,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [← wi a,Complex.ofReal_mul]
    simp only [C,anchorContribution,sub_eq_add_neg,fourier_add]
    ring
  have ic (a : ℕ) : Integrable (C a) AddCircle.haarAddCircle :=
    (continuous_anchorContribution p a).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ri (a : ℕ) (ha : a ∈ Icc 1 p) : 0 ≤ (∫ α, C a α ∂AddCircle.haarAddCircle).re := by
    change 0 ≤ (∫ α, anchorContribution p a α ∂AddCircle.haarAddCircle).re
    rw [contribution_eq_row ha,Complex.re_sum]
    exact sum_nonneg fun b _ => by simp only [Complex.ofReal_re]; exact mul_nonneg (mul_nonneg (anchorWeight_nonneg p a) vonMangoldt_nonneg) vonMangoldt_nonneg
  have rle (a : ℕ) (ha : a ∈ Icc 1 p) : r a ≤ 3 := by
    have frac : (a : ℝ)/p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast (mem_Icc.mp ha).2)
    have w : Sine.weight (a/(p:ℝ)) ≤ 1 := by
      simpa [Sine.weight,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (π*(a/(p:ℝ)))) 2
    exact (mul_le_of_le_one_right (exp_pos _).le w).trans ((exp_le_exp.mpr frac).trans (by linarith only [exp_one_lt_d9]))
  have total := congrArg Complex.re ((signedFourierIntegral_eq_sum_contributions hp).symm.trans
    (signedFourierIntegral_eq_signedCount hp))
  simp only [Complex.re_sum,Complex.ofReal_re] at total
  simp_rw [term,integral_finsetSum _ (fun a _ => (ic a).const_mul (r a : ℂ)),
    integral_const_mul,Complex.re_sum,Complex.re_ofReal_mul]
  rw [← total, mul_sum]
  exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (rle a ha) (ri a ha)

end
end PrimeRelations.SignedBridge.Shortcut
end
