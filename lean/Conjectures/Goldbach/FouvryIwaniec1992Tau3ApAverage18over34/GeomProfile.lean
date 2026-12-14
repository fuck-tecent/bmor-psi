import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileLog

/-!
# Uniform profile estimate from the two geometric inequalities

Under the elementary support bound and the Weil bound, height comparison
and level exchange suffice to remove M from the main term when M ≤ R.
-/

namespace Dwork.Tau.Mean.Geom
open Real

theorem profile_bound {E : ℝ → ℝ → ℝ → ℝ}
    (hne : ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T → 0 ≤ E M R T)
    (ht : ThinBound E) (hw : WeilBound E) (hh : HeightStep E) (hl : LevelStep E) :
    ProfileBound E := by
  intro ε hε
  obtain ⟨C,hC⟩ := Profile.control_bound (Profile.controlled hne ht hw hh hl) hε
  refine ⟨exp C, exp_pos C, ?_⟩
  intro M R T hM hR hT
  have hM₁ : 1 ≤ M := by linarith
  have hM₀ := one_pos.trans_le hM₁
  have hR₀ := hM₀.trans_le hR
  have hT₀ := one_pos.trans_le hT
  have hl' := hC (log M) (log R) (log T) ((exp_log hM₀).symm ▸ hM)
    (log_nonneg hM₁) (log_le_log hM₀ hR) (log_nonneg hT)
  have h := (Profile.exp_logE E (log M) (log R) (log T)).trans (exp_monotone hl')
  rw [exp_add, exp_add, exp_monotone.map_max, ← Profile.sqrt_exp,
    Profile.scale_exp, exp_log hM₀, exp_log hR₀, exp_log hT₀] at h
  apply h.trans
  rw [mul_assoc, mul_comm (max R (√T))]
  have hv : max R (√T) ≤ R + √T :=
    max_le (le_add_of_nonneg_right (sqrt_nonneg _)) (le_add_of_nonneg_left hR₀.le)
  gcongr

end Dwork.Tau.Mean.Geom
