import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureCoverDefs

/- TwoPressureIntegral -/
section

/-! A different slope can be chosen for each value of the projection.
The integral costs at most one exponential moment per available slope. -/

namespace Lin2.Pressure
open Finset MeasureTheory LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate

theorem integral_le {L : ℕ} {u : ℂ} {A : Finset (ℝ × ℝ)}
    (hA : ∀ a ∈ A, Bound u a.1 a.2) {P : ℝ → ℝ} (hP : Continuous P)
    {n B : ℝ} (hn : 0 ≤ n) (hn' : n ≤ L)
    (he : ∀ x : ℝ, ∃ a ∈ A, P x ≤ Real.exp (n * (-B + a.1 * (conj u*z L x).re - a.2))) :
    (∫ x in line, P x) ≤ Real.exp (-n*B) * (1 + 10*(A.card:ℝ)) := by
  let W (a : ℝ × ℝ) (x : ℝ) := Real.exp ((L : ℝ) * (a.1*(conj u*z L x).re - a.2))
  have hw (a : ℝ × ℝ) : Continuous (W a) := by
    unfold W z phase
    fun_prop
  have hp (x : ℝ) : P x ≤ Real.exp (-n*B) * (1 + ∑ a ∈ A, W a x) := by
    obtain ⟨a,ha,hax⟩ := he x
    rw [show n * (-B + a.1*(conj u*z L x).re - a.2) =
        -n*B + n*(a.1*(conj u*z L x).re - a.2) by ring, Real.exp_add] at hax
    refine hax.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rcases le_total (a.1*(conj u*z L x).re - a.2) 0 with h|h
    · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hn h)).trans
        (le_add_of_nonneg_right (sum_nonneg (fun _ _ => (Real.exp_pos _).le)))
    · have hax' : Real.exp (n*(a.1*(conj u*z L x).re - a.2)) ≤ W a x :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn' h)
      exact hax'.trans ((single_le_sum (f := fun b => W b x)
        (fun _ _ => (Real.exp_pos _).le) ha).trans (le_add_of_nonneg_left one_pos.le))
  have hc : Continuous (fun x => ∑ a ∈ A, W a x) :=
    continuous_finsetSum _ fun a _ => hw a
  have hd : Continuous (fun x => Real.exp (-n*B) * (1 + ∑ a ∈ A, W a x)) :=
    continuous_const.mul (continuous_const.add hc)
  rw [line, ← intervalIntegral.integral_of_le zero_le_one]
  refine (intervalIntegral.integral_mono_on zero_le_one (hP.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _) (fun x _ => hp x)).trans ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    intervalIntegrable_const (hc.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_finsetSum (fun a _ => (hw a).intervalIntegrable _ _)]
  simp only [sub_zero, one_smul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add_right
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact hA a ha L

end Lin2.Pressure

end
