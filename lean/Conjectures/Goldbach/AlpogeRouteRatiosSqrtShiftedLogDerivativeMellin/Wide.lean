import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
namespace ShiftedLogMellin
open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open scoped BigOperators Topology Classical
noncomputable section

def ldConst {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) : ℝ :=
  grhLogDerivConst η + ∑' n : ℕ, ‖LSeries.term (fun m : ℕ => χ (m : ZMod q) * (vonMangoldt m : ℂ)) 2 n‖

theorem ldConst_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) {η : ℝ} (hη : 0<η) :
    0 ≤ ldConst χ η := add_nonneg (grhLogDerivConst_pos hη).le (tsum_nonneg fun _ => norm_nonneg _)

theorem wide_bound (hGRH : GRH) {q : ℕ} [NeZero q] (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 1/2+η ≤ z.re) :
    ‖deriv χ.LFunction z / χ.LFunction z‖ ≤ ldConst χ η * Real.log ((q:ℝ)*(2+|z.im|)) := by
  let c := fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)
  let M := ∑' n : ℕ, ‖LSeries.term c 2 n‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hbig : (6:ℝ) ≤ (q:ℝ)*(2+|z.im|) := by nlinarith only [hq3, mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (abs_nonneg z.im)]
  have hlog : 1 ≤ Real.log ((q:ℝ)*(2+|z.im|)) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have hc : ldConst χ η = grhLogDerivConst η+M := rfl
  by_cases h2 : z.re ≤ 2
  · apply (nonprincipal_grh_logDeriv_le hGRH hq χ hχ hη hz h2).trans
    exact mul_le_mul_of_nonneg_right (by rw [hc]; linarith only [hM]) (by linarith)
  have hz1 : 1 < z.re := by linarith
  rw [nonprincipal_logDeriv_eq_neg_LSeries χ hz1,norm_neg]
  have hs := nonprincipal_twist_vonMangoldt_summable χ hz1
  have hs2 := nonprincipal_twist_vonMangoldt_summable χ (s:=2) (by norm_num)
  calc
    _ ≤ ∑' n : ℕ, ‖LSeries.term c z n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ M := hs.norm.tsum_le_tsum (LSeries.norm_term_le_of_re_le_re c (by simpa using le_of_not_ge h2)) hs2.norm
    _ ≤ ldConst χ η := by rw [hc]; linarith only [grhLogDerivConst_pos hη]
    _ ≤ _ := le_mul_of_one_le_right (ldConst_nonneg χ hη) hlog

end
end ShiftedLogMellin
