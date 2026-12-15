import Mathlib
import Conjectures.Goldbach.Mordell1917RamanujanTauMultiplicativity

open Filter Asymptotics UpperHalfPlane ModularForm
open scoped MatrixGroups
namespace ShimBoundary

noncomputable def a (p : ℕ) : ℝ := (MordellReduction.tau p : ℝ) / Real.sqrt ((p : ℝ)^11)

-- Use the Fourier coefficient identification in the Mordell module.
lemma boundTau : ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime →
    |(MordellReduction.tau p : ℝ)| ≤ C * (p : ℝ)^12 := by
  have h := ModularFormClass.qExpansion_isBigO (k := 12) (by norm_num) (Γ := 𝒮ℒ)
    CuspForm.discriminant
  rw [Subgroup.strictWidthInfty_SL2Z] at h
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  rw [isBigOWith_iff, eventually_atTop] at hb
  obtain ⟨N,hN⟩ := hb
  let B := ∑ n ∈ Finset.range N, |(MordellReduction.tau n : ℝ)|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨C+B, by positivity, fun p hp => ?_⟩
  by_cases hn : N ≤ p
  · have he : (MordellReduction.tau p : ℂ) = (qExpansion 1 ModularForm.discriminant).coeff p := by
      rw [MordellReduction.tau_eq_frozen p hp.one_le, GoldbachMomentShadow.frozenTauFourier]
    have H : ‖(MordellReduction.tau p : ℂ)‖ ≤ C * (p:ℝ)^12 := by
      rw [he]
      simpa [CuspForm.coe_discriminant] using hN p hn
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] at H
    exact H.trans (by gcongr; linarith)
  · have h1 : |(MordellReduction.tau p : ℝ)| ≤ B :=
      Finset.single_le_sum (f := fun n => |(MordellReduction.tau n : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hn))
    exact h1.trans ((by linarith : B ≤ C+B).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by exact_mod_cast hp.one_le))))

lemma growth : ∃ X : ℝ, 1 < X ∧ ∀ p : ℕ, p.Prime → ∀ x : ℝ, X < x →
    (|a p|+1)^2 * (p:ℝ)^(-x) < 1 := by
  obtain ⟨C,hC,h⟩ := boundTau
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C+1) (by norm_num : (1:ℝ)<2)
  refine ⟨↑((n+12)*2 : ℕ), by norm_cast; omega, fun p hp x hx => ?_⟩
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  have hs : 1 ≤ Real.sqrt ((p:ℝ)^11) := Real.one_le_sqrt.mpr (one_le_pow₀ hp1.le)
  have ha : |a p| ≤ C * (p:ℝ)^12 := by
    rw [a, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_self (abs_nonneg _) hs).trans (h p hp)
  have hc : C+1 ≤ (p:ℝ)^n :=
    hn.le.trans (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _)
  have hu : |a p|+1 ≤ (p:ℝ)^(n+12) := by
    rw [pow_add]
    calc
      _ ≤ (C+1)*(p:ℝ)^12 := by linarith [one_le_pow₀ (n := 12) hp1.le]
      _ ≤ _ := by gcongr
  rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  apply lt_of_le_of_lt _ (Real.rpow_lt_rpow_of_exponent_lt hp1 hx)
  rw [Real.rpow_natCast, pow_mul] <;> gcongr

end ShimBoundary
