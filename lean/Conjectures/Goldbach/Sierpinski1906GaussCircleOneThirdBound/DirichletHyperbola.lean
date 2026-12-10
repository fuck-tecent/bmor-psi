import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.Abel
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.EulerMaclaurin
import Conjectures.Goldbach.Sierpinski1906GaussCircleOneThirdBound.Operations
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/- Adapted from the AnalyticNumberTheory project by lixiang90, AnalyticNumberTheory.DivisorProblems.DirichletHyperbola. Apache License 2.0. -/

noncomputable section

open Finset Filter Asymptotics

open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
   Topology

open Sierpinski1906GaussCircleOneThirdBoundAux.AnalyticTools.Summation Sierpinski1906GaussCircleOneThirdBoundAux.DirichletSeries

namespace Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems

section PartialSumsAndHyperbola

end PartialSumsAndHyperbola

section DirichletDivisorTheorem

end DirichletDivisorTheorem

section SeriesHelpers

theorem summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

theorem tail_sum_one_div_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k => by
    dsimp only [g]
    have hk0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (k + N)
    exact sub_nonneg.mpr (inv_anti₀ hk0 hle)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k =
      (N : ℝ)⁻¹ - ((K + N : ℕ) : ℝ)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [g]
      have hcast : ((K + 1 + N : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast]
      ring
  have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, g k) atTop (𝓝 (N : ℝ)⁻¹) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_add_atTop_nat N
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hg_hasSum : HasSum g (N : ℝ)⁻¹ :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (N : ℝ)⁻¹).mpr htend
  have htail_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ ∑' k : ℕ, g k := by
        refine htail_sum.tsum_le_tsum (fun k => ?_) hg_hasSum.summable
        have hm0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
        have hm1 : (0 : ℝ) < (k + N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((k + (N + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hsub : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        dsimp only [g]
        have hg_eq : ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ =
            1 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
          field_simp [hm0.ne', hm1.ne']
          linarith
        rw [hg_eq]
        refine one_div_le_one_div_of_le (mul_pos hm0 hm1) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hm1.le
    _ = (N : ℝ)⁻¹ := hg_hasSum.tsum_eq

theorem abs_sum_Icc_div_sq_sub_tsum_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (hs : Summable (fun n : ℕ => c n / (n : ℝ) ^ 2)) {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2| ≤ (N : ℝ)⁻¹ := by
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hrange : ∑ d ∈ Finset.range (N + 1), c d / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 := by
    have h0 : c 0 / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N),
      Finset.sum_insert (by simp), zero_add, h0, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hrange] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2 =
      -∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable (fun k : ℕ => c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr hs
  have htail1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc |∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2|
      ≤ ∑' k : ℕ, ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine htail_sum.norm.tsum_le_tsum (fun k => ?_) htail1
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((k + (N + 1) : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right (hc _) (sq_nonneg _)
    _ ≤ (N : ℝ)⁻¹ := tail_sum_one_div_sq_le hN

end SeriesHelpers

section SigmaOneAverageOrder

end SigmaOneAverageOrder

section TotientAverageOrder

end TotientAverageOrder

section SquarefreeCounting

end SquarefreeCounting

end Sierpinski1906GaussCircleOneThirdBoundAux.DivisorProblems
