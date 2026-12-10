import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Conclusion
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Weighted
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Budget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Boundary
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedPrincipalBudget.Integral

/- 基于题库版本 34052352 的 SqrtPrincipalEndpoint，对集中选择权重新估计。 -/
open MeasureTheory Set
open SqrtPrincipalEndpoint
namespace ConcentratedBudget

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem conclusion (hS : ∀ x : ℝ, 73.2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)-x| ≤
    Real.sqrt x*(Real.log x)^2/(8*Real.pi)) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (count N) ∧
      |(∑' p : ℕ × ℕ, count N p) -
        (Real.pi/8)*(N : ℝ)^2*(∫ u in Set.Ioi (0 : ℝ), u^2*w u)| /
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/1024) := by
  dsimp only
  intro N hN
  let x : ℝ := N
  have hxB : 4000000000000000000 ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn : 0 < N := by omega
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(SelectorDraft.sinc u)^2
  have hw : w = ConcentratedMoments.weight := by
    funext u
    dsimp only [w,ConcentratedMoments.weight,ConcentratedMoments.base,SelectorDraft.sinc,ConcentratedMoments.sincFn]
    ring
  have hD : Differentiable ℝ w := hw ▸ ConcentratedMoments.weight_diff
  have hfac : w = fun u => (u^64 * Real.exp (64*(1-u))) * SelectorDraft.w u := by
    funext u
    dsimp only [w,SelectorDraft.w]
    rw [show 84*(1-u) = 64*(1-u)+20*(1-u) by ring,Real.exp_add]
    ring
  have hC : Continuous (deriv w) := by
    rw [hfac]
    apply ContDiff.continuous_deriv_one
    exact (show ContDiff ℝ 1 (fun u : ℝ => u^64 * Real.exp (64*(1-u))) by fun_prop).mul
      (contDiff_one_iff_deriv.mpr ⟨SelectorDraft.w_hasDeriv,SelectorDraft.w_deriv_cont⟩)
  have hB (u : ℝ) (hu : 0 < u) : |deriv w u| ≤ Real.exp (84*(1-u))*(64*u^63+88*u^64) := by
    rw [hw]; exact ConcentratedMoments.weight_bound u hu
  have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments
  dsimp only at hM
  have hW (u : ℝ) (hu : 0 < u) : |w u| ≤ 4*u^2*Real.exp (20*(1-u)) := by
    have h : 0 ≤ w u ∧ w u ≤ SelectorDraft.w u := hM.1 u hu.le
    rw [abs_of_nonneg h.1]
    exact h.2.trans ((le_abs_self _).trans (SelectorDraft.w_abs_bound u hu))
  have hDecay := AbelBoundary.w_tendsto w hW
  have hSum := Weighted.hasSum_weighted_of_integrable hx hD hC hDecay
    (ConcentratedBudget.integrableOn_weighted_deriv x hC hB)
  let f := fun p : ℕ × ℕ =>
    Real.sqrt ((p.1:ℝ)/x * ((p.2:ℝ)/x)) *
      ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
      w (((p.1:ℝ)+(p.2:ℝ))/x)
  let I := ∫ u in Ioi (0:ℝ), Weighted.G (x*u)*(-deriv w u)
  let J := ∫ u in Ioi (0:ℝ), u^2*w u
  have hs : HasSum f (x⁻¹*I) := by
    convert hSum.mul_left x⁻¹ using 1
    funext p
    have he : (p.1:ℝ)/x * ((p.2:ℝ)/x) = ((p.1:ℝ)*(p.2:ℝ))/x^2 := by ring
    dsimp only [f,Weighted.c]
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hx.le,Real.sqrt_mul (by positivity)]
    ring
  change Summable f ∧ |(∑' p, f p) - (Real.pi/8)*x^2*J|/(x*(N.totient:ℝ)) ≤ 1/1024
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq]
  have hI := ConcentratedBudget.Boundary.ideal w (deriv w)
    (fun u => (hD u).hasDerivAt) hC hW hB
  obtain ⟨_,_,_,hi₁,hi₂,hm₁,hm₂,_⟩ := hM
  have hk : 0 ≤ K x := by unfold K; positivity
  have hE := ConcentratedBudget.integrated_error Weighted.G (deriv w) (K x) x hk hx1
    (fun u hu => scaled hx1 hu (fun y hy => psi_envelope hS hy))
    (ConcentratedBudget.integrableOn_G_mul_neg_deriv hx hC hB) hI.1 hi₁ hi₂ hm₁ hm₂
  rw [hI.2] at hE
  change |I - Real.pi/24*x^3*(3*J)| ≤ _ at hE
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hpow : x^(5/2:ℝ) = x^2*Real.sqrt x := by
    rw [show (5/2:ℝ) = 2+1/2 by norm_num,Real.rpow_add hx,Real.rpow_two,Real.sqrt_eq_rpow]
  have hφratio : x / N.totient ≤ 8*x^(1/160:ℝ) := totient_bound hn
  calc
    _ = |I - Real.pi/24*x^3*(3*J)| / (x^2*(N.totient:ℝ)) := by
      rw [show x⁻¹*I - Real.pi/8*x^2*J = (I - Real.pi/24*x^3*(3*J))/x by field_simp; ring,
        abs_div,abs_of_pos hx]
      ring
    _ ≤ (1700*K x*x^(5/2:ℝ)+4200*(K x)^2*x^2)/(x^2*(N.totient:ℝ)) :=
      div_le_div_of_nonneg_right hE (by positivity)
    _ = (x/N.totient)*(1700*K x/Real.sqrt x+4200*(K x)^2/x) := by
      rw [hpow]
      field_simp
      linear_combination 1700 * K x * (Real.sq_sqrt hx.le)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hφratio (by positivity)).trans (ConcentratedBudget.budget hxB)
end ConcentratedBudget
