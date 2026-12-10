import Conjectures.Goldbach.AlpogeRoutePrincipalAbelEffectiveError
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel.Moments
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel.Boundary
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel.Weighted
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrincipalAbel.Join

/- The selector estimates used below are SelectorDraft.w_deriv_bound and
w_abs_bound, together with AbelBoundary.w_tendsto, from goldbach-proofs
AlpogeRoutePrincipalAbelEffectiveError at revision 5b29ff14 (Apache-2.0). -/
open MeasureTheory Set SqrtAbelWeighted

namespace SqrtAbelEffective
noncomputable section

def count (N : ℝ) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1:ℝ)/N*((p.2:ℝ)/N)) * ArithmeticFunction.vonMangoldt p.1 *
    ArithmeticFunction.vonMangoldt p.2 * SelectorDraft.w (((p.1:ℝ)+(p.2:ℝ))/N)

theorem estimate (N L : ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hG : ∀ u > 0, |G (N*u)-Real.pi/24*(N*u)^3| ≤
      ((4/5)*L*N^(5/2:ℝ))*((1+u)^2*u^(5/2:ℝ)) +
      ((9/8)*L^2*N^2)*((1+u)^4*u^2)) :
    Summable (count N) ∧
    |(∑' p : ℕ × ℕ, count N p) - (Real.pi/8)*N^2*(∫ u in Ioi (0:ℝ), u^2*SelectorDraft.w u)| ≤
      256000*L*N^(3/2:ℝ) + 1160000*L^2*N := by
  have hD : Differentiable ℝ SelectorDraft.w := SelectorDraft.w_hasDeriv
  have hC := SelectorDraft.w_deriv_cont
  have hB := SelectorDraft.w_deriv_bound
  have hT := AbelBoundary.w_tendsto SelectorDraft.w SelectorDraft.w_abs_bound
  have hsum := (SqrtAbelWeighted.hasSum_weighted hN hD hC hT hB).div_const N
  have hf : count N = (fun p : ℕ × ℕ => (wt p.1*wt p.2*
      SelectorDraft.w (((p.1:ℝ)+(p.2:ℝ))/N))/N) := by
    funext p
    rw [count,show (p.1:ℝ)/N*((p.2:ℝ)/N)=((p.1:ℝ)*(p.2:ℝ))/N^2 by ring,
      Real.sqrt_div (by positivity),Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq hN.le]
    unfold wt
    ring
  rw [hf]
  refine ⟨hsum.summable,?_⟩
  rw [hsum.tsum_eq]
  obtain ⟨hI,hid⟩ := SqrtAbelBoundary.ideal SelectorDraft.w (deriv SelectorDraft.w)
    (fun u => (hD u).hasDerivAt) hC SelectorDraft.w_abs_bound hB
  obtain ⟨pI,pb⟩ := SqrtAbelMoments.first (deriv SelectorDraft.w) hC hB
  obtain ⟨qI,qb⟩ := SqrtAbelMoments.second (deriv SelectorDraft.w) hC hB
  have e := SqrtAbelJoin.integrated_error G (deriv SelectorDraft.w) L N hL hN hG
    (integrableOn_G_mul_neg_deriv hN hC hB) hI pI qI pb qb
  rw [hid] at e
  have hpow : N^(5/2:ℝ)=N^(3/2:ℝ)*N := by
    rw [show (5/2:ℝ)=3/2+1 by norm_num,Real.rpow_add_one hN.ne']
  rw [hpow] at e
  let I := ∫ u in Ioi (0:ℝ), G (N*u)*(-deriv SelectorDraft.w u)
  let J := ∫ u in Ioi (0:ℝ), u^2*SelectorDraft.w u
  change |I/N-(Real.pi/8)*N^2*J| ≤ _
  change |I-(Real.pi/24*N^3)*(3*J)| ≤ _ at e
  rw [show I/N-(Real.pi/8)*N^2*J = (I-(Real.pi/24*N^3)*(3*J))/N by field_simp; ring,
    abs_div,abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  exact e.trans_eq (by ring)

end
end SqrtAbelEffective

