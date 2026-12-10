import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Cumulative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Totient
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Integral
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Moments
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Boundary
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalEndpoint.Psi
import Conjectures.Goldbach.AlpogeRoutePrincipalAbelEffectiveError

open MeasureTheory Set
namespace SqrtPrincipalEndpoint

theorem conclusion (hS : ∀ x : ℝ, 73.2 ≤ x →
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n)-x| ≤
    Real.sqrt x*(Real.log x)^2/(8*Real.pi)) : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    let count := fun (N : ℕ) (p : ℕ × ℕ) =>
      Real.sqrt ((p.1 : ℝ)/N * ((p.2 : ℝ)/N)) *
        ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
        w (((p.1 : ℝ)+(p.2 : ℝ))/N)
    ∀ N : ℕ, 4000000000000000000 ≤ N →
      Summable (count N) ∧
      |(∑' p : ℕ × ℕ, count N p) -
        (Real.pi/8)*(N : ℝ)^2*(∫ u in Set.Ioi (0 : ℝ), u^2*w u)| /
          ((N : ℝ)*(N.totient : ℝ)) ≤ 1/8) := by
  dsimp only
  intro N hN
  let x : ℝ := N
  have hxB : 4000000000000000000 ≤ x := by dsimp only [x]; exact_mod_cast hN
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hn : 0 < N := by omega
  have hφ : 0 < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hn
  have hD : Differentiable ℝ SelectorDraft.w := SelectorDraft.w_hasDeriv
  have hC := SelectorDraft.w_deriv_cont
  have hB := SelectorDraft.w_deriv_bound
  have hDecay := AbelBoundary.w_tendsto SelectorDraft.w SelectorDraft.w_abs_bound
  have hSum := Weighted.hasSum_weighted hx hD hC hDecay hB
  let f := fun p : ℕ × ℕ =>
    Real.sqrt ((p.1:ℝ)/x * ((p.2:ℝ)/x)) *
      ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
      SelectorDraft.w (((p.1:ℝ)+(p.2:ℝ))/x)
  let I := ∫ u in Ioi (0:ℝ), Weighted.G (x*u)*(-deriv SelectorDraft.w u)
  let J := ∫ u in Ioi (0:ℝ), u^2*SelectorDraft.w u
  have hs : HasSum f (x⁻¹*I) := by
    convert hSum.mul_left x⁻¹ using 1
    funext p
    have he : (p.1:ℝ)/x * ((p.2:ℝ)/x) = ((p.1:ℝ)*(p.2:ℝ))/x^2 := by ring
    dsimp only [f,Weighted.c]
    rw [he,Real.sqrt_div (by positivity),Real.sqrt_sq hx.le,Real.sqrt_mul (by positivity)]
    ring
  change Summable f ∧ |(∑' p, f p) - (Real.pi/8)*x^2*J|/(x*(N.totient:ℝ)) ≤ 1/8
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq]
  have hI := Boundary.ideal SelectorDraft.w (deriv SelectorDraft.w)
    (fun u => (hD u).hasDerivAt) hC SelectorDraft.w_abs_bound hB
  have hm1 := Moments.first (deriv SelectorDraft.w) hC hB
  have hm2 := Moments.second (deriv SelectorDraft.w) hC hB
  have hk : 0 ≤ K x := by unfold K; positivity
  have hE := integrated_error Weighted.G (deriv SelectorDraft.w) (K x) x hk hx1
    (fun u hu => scaled hx1 hu (fun y hy => psi_envelope hS hy))
    (Weighted.integrableOn_G_mul_neg_deriv hx hC hB) hI.1 hm1.1 hm2.1 hm1.2 hm2.2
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
    _ ≤ (256000*K x*x^(5/2:ℝ)+1160000*(K x)^2*x^2)/(x^2*(N.totient:ℝ)) :=
      div_le_div_of_nonneg_right hE (by positivity)
    _ = (x/N.totient)*(256000*K x/Real.sqrt x+1160000*(K x)^2/x) := by
      rw [hpow]
      field_simp
      linear_combination 256000 * K x * (Real.sq_sqrt hx.le)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hφratio (by positivity)).trans (budget hxB)
end SqrtPrincipalEndpoint
