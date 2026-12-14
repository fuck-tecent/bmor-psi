import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Independent proof of the statement from WestriverOfJLU/goldbach-1745928,
-- revision 70e18424dccaf9bf10046fb1056d89d5220acc25, Goldbach1745928/SieveCalculus.lean,
-- Goldbach1745928.SieveCalculus.profile_difference_tail.
theorem Conjectures.Goldbach.PortSieveProfileInverseSquareTail : (by
  classical
  exact
    ∀ (D : ℝ → ℝ) (s₀ s : ℝ),
      3 ≤ s₀ →
      s₀ ≤ s →
      AntitoneOn D (Set.Ici 2) →
      (∀ u ≥ s₀, HasDerivAt (fun v => v * D v) (-D (u - 1)) u) →
      D s ≤ (s₀ ^ 2 * D s₀) / s ^ 2) := by
  intro D s₀ s h₀ hs hD hd
  let F : ℝ → ℝ := fun v => v * (v * D v)
  have hF (u : ℝ) (hu : s₀ ≤ u) :
      HasDerivAt F (u * (D u - D (u-1))) u := by
    convert (hasDerivAt_id' u).mul (hd u hu) using 1
    ring
  have ha : AntitoneOn F (Set.Ici s₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici s₀)
    · exact fun u hu => (hF u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hF u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have h : s₀ ≤ u := interior_subset hu
      rw [(hF u h).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (sub_nonpos.mpr (hD (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) (by linarith)))
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < s))).mpr
  simpa only [F, sq, mul_assoc, mul_left_comm, mul_comm] using
    ha (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
