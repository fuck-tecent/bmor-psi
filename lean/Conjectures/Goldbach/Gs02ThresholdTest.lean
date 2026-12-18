import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.IntermediateValue

theorem Conjectures.Goldbach.Gs02ThresholdTest : (by
  classical
  exact
    ∀ (S : Finset ℕ) (A B : ℕ → ℝ), S.Nonempty →
      (∀ i ∈ S, 0 < A i ∧ 0 < B i) →
      let F := fun t : ℝ => ∑ i ∈ S, A i * Real.tanh (B i*t)
      ∀ D s : ℝ, 0 < D → 0 < s → ((∃ t : ℝ, s ≤ t ∧ D*t = F t) ↔ D*s ≤ F s)) := by
  intro S A B _ h F D s hD hs
  have hd (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    have q := (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne'
    rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq] at q
    rw [show Real.tanh = (fun y => Real.sinh y / Real.cosh y) from
      funext Real.tanh_eq_sinh_div_cosh]
    exact q
  have df : Differentiable ℝ Real.tanh := fun x => (hd x).differentiableAt
  constructor
  · rintro ⟨t, hst, he⟩
    have ht := hs.trans_le hst
    have hc : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Ici _) df.continuous.continuousOn
        df.differentiableOn ?_
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hd x).deriv, (hd y).deriv]
      apply one_div_le_one_div_of_le (pow_pos (Real.cosh_pos x) 2)
      apply pow_le_pow_left₀ (Real.cosh_pos x).le
      rw [Real.cosh_le_cosh, abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxy)]
      exact hxy
    calc
      D * s = s / t * F t := by
        rw [← he, mul_left_comm, div_mul_cancel₀ _ ht.ne']
      _ ≤ F s := by
        unfold F
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (h i hi).1.le
        have hq := hc.2 (Set.mem_Ici.mpr (mul_pos (h i hi).2 ht).le)
          (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (div_pos hs ht).le
          (sub_nonneg.mpr ((div_le_one ht).mpr hst)) (add_sub_cancel _ _)
        simpa only [smul_eq_mul, Real.tanh_zero, mul_zero, add_zero,
          mul_left_comm (s / t) (B i), div_mul_cancel₀ _ ht.ne'] using hq
  · intro hstart
    have bound (x : ℝ) : F x ≤ ∑ i ∈ S, A i := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_of_le_one_right (h i hi).1.le (Real.tanh_lt_one _).le
    let u := (∑ i ∈ S, A i) / D
    have hu : s ≤ u := (le_div_iff₀' hD).mpr (hstart.trans (bound s))
    have hend : F u ≤ D * u := by
      unfold u
      rw [mul_div_cancel₀ _ hD.ne']
      exact bound _
    have cf : Continuous F := by
      unfold F
      refine continuous_finsetSum S fun i _ => ?_
      exact continuous_const.mul (df.continuous.comp (continuous_const.mul continuous_id'))
    have cg : Continuous (fun x => D * x - F x) :=
      (continuous_const.mul continuous_id').sub cf
    obtain ⟨t, hts, ht⟩ := intermediate_value_Icc hu cg.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (D * s - F s) (D * u - F u) from
        ⟨sub_nonpos.mpr hstart, sub_nonneg.mpr hend⟩)
    exact ⟨t, hts.1, sub_eq_zero.mp ht⟩
