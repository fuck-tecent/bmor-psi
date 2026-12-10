import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ErrorIntegration
open scoped Topology Classical
open Complex Real Set Filter MeasureTheory GoldbachDensity
open GouIntegratedRatios GouBarnesKernel GouMellinMoment GouErrorIntegration GouMainContours GouSmoothedBounds GouMellinSelector
namespace GouPrimitiveApprox
noncomputable section

theorem constant_bound : ‖(((1/(2*Real.pi):ℝ):ℂ))^2‖≤1 := by
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h:0≤(1/(2*Real.pi):ℝ):=by positivity
  have h1:(1/(2*Real.pi):ℝ)≤1:=(div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  nlinarith

theorem pairs_centered (q:ℕ) [NeZero q] (hq:1<q) (N:ℝ):
    (fun p:ℝ×ℝ=>GouInductionError.pairs q (scaled N (freq p)))=centeredPairs q N := by
  funext p
  rw [GouInductionError.pairs_eq]
  unfold centeredPairs GouParityRecovery.prim
  apply Finset.sum_congr rfl
  intro χ hχ
  have hp:χ.IsPrimitive:=(Finset.mem_filter.mp hχ).2
  simp only [GouMellinProduct.centered,if_neg (GouRatioBounds.primitive_nontrivial hq hp),
    if_neg (GouRatioBounds.primitive_nontrivial hq hp.inv),sub_zero]

theorem individual_difference (hGRH:GouRatioBounds.GRH) (q:ℕ) [NeZero q] (hq:1<q)
    {N η:ℝ} (hN:32≤N) (hη:0<η) (hη1:η≤1/16):
    ‖GouAveraging.average (fun p=>GouInductionError.pairs q (scaled N (freq p)))-
      (N:ℂ)*(GouConductorProjection.count q:ℂ)*line (N/(q:ℝ)) (2*η) q‖≤
      N^(1+2*η)*((∫p:ℝ×ℝ,‖error q η p‖)+(∫p:ℝ×ℝ,‖delta q η p‖)) := by
  rw [pairs_centered q hq N,average_centeredPairs hGRH q hN hη hη1]
  have hline:=GouBarnesAssembly.weighted_eq_line q (show 0<N by linarith) hη hη1
  have he:(N:ℂ)*(GouConductorProjection.count q:ℂ)*line (N/(q:ℝ)) (2*η) q=
      (((1/(2*Real.pi):ℝ):ℂ))^2*((GouConductorProjection.count q:ℂ)*(∫p:ℝ×ℝ,weighted N q η p)):=by
    linear_combination -(GouConductorProjection.count q:ℂ)*hline
  rw [he,← mul_sub,norm_mul]
  calc
    _ ≤ 1*‖(∫p:ℝ×ℝ,moment q N η p)-(GouConductorProjection.count q:ℂ)*(∫p:ℝ×ℝ,weighted N q η p)‖:=
      mul_le_mul_of_nonneg_right constant_bound (norm_nonneg _)
    _ ≤ _:=by simpa only [one_mul] using difference_bound hGRH q (show 0<N by linarith) hη hη1

theorem uniform_difference (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:GouRatiosInput.RC ω):
    ∃η₀:ℝ,0<η₀ ∧ η₀≤1/16 ∧ ∀η:ℝ,0<η → η<η₀ → ∀ε:ℝ,0<ε →
      ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q],3≤q → ∀N:ℝ,32≤N →
        ‖GouAveraging.average (fun p=>GouInductionError.pairs q (scaled N (freq p)))-
          (N:ℂ)*(GouConductorProjection.count q:ℂ)*line (N/(q:ℝ)) (2*η) q‖≤
          C*N^(1+2*η)*(q:ℝ)^(1-ω+105*η+ε) := by
  obtain ⟨a,ha,hb⟩:=integrated_RC hGRH hω hRC
  refine ⟨min a (1/16),lt_min ha (by norm_num),min_le_right _ _,?_⟩
  intro η hη hηa ε hε
  have hη1:η≤1/16:=(hηa.trans_le (min_le_right _ _)).le
  obtain ⟨A,hA,hR⟩:=hb η hη (hηa.trans_le (min_le_left _ _)) ε hε
  obtain ⟨B,hB,hD⟩:=integrated_delta hη hη1 hε
  refine ⟨A+B,by positivity,?_⟩
  intro q _ hq N hN
  have hd:(∫p:ℝ×ℝ,‖delta q η p‖)≤B*(q:ℝ)^(1-ω+105*η+ε):=by
    exact (hD q).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤q by omega)) (by linarith)) hB.le)
  calc
    _ ≤ N^(1+2*η)*((∫p:ℝ×ℝ,‖error q η p‖)+(∫p:ℝ×ℝ,‖delta q η p‖)):=
      individual_difference hGRH q (by omega) hN hη hη1
    _ ≤ N^(1+2*η)*(A*(q:ℝ)^(1-ω+105*η+ε)+B*(q:ℝ)^(1-ω+105*η+ε)):=by
      gcongr
      exact hR q hq
    _ = _:=by ring

end
end GouPrimitiveApprox
