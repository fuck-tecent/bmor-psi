import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAsymptoticSplice
import Mathlib.Analysis.SpecificLimits.Normed

namespace SelectionLeinster

open Filter Topology

theorem residue_term_eventually (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (((C*n : ℕ) : ℝ)*256/(2:ℝ)^(n^4)) + 1/(2:ℝ)^n < 1+ε := by
  have h0 : Tendsto (fun n : ℕ => (256*(C:ℝ))*((n:ℝ)*(1/2:ℝ)^n))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_self_mul_const_pow_of_lt_one
      (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (256*(C:ℝ))
  have h1 : Tendsto (fun n : ℕ => Real.exp ((256*(C:ℝ))*((n:ℝ)*(1/2:ℝ)^n)))
      atTop (𝓝 1) := by
    have he : Tendsto Real.exp (𝓝 (0:ℝ)) (𝓝 (1:ℝ)) := by
      simpa only [Real.exp_zero] using (Real.continuous_exp.continuousAt (x := (0:ℝ))).tendsto
    exact he.comp h0
  have h2 : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h1.add h2).eventually_lt_const (show (1:ℝ)+0 < 1+ε by linarith)
  filter_upwards [h3,eventually_ge_atTop 1] with n hn hn1
  have hn4 : n ≤ n^4 := by
    have he : n^4=n*n^3 := by ring
    rw [he]
    exact Nat.le_mul_of_pos_right n (by positivity)
  have hh : (1/(2:ℝ)^n) = (1/2:ℝ)^n := one_div_pow _ _ |>.symm
  rw [hh]
  refine lt_of_le_of_lt (add_le_add (Real.exp_le_exp.mpr ?_) le_rfl) hn
  calc
    _ ≤ ((C*n:ℕ):ℝ)*256/(2:ℝ)^n := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_right₀ (by norm_num) hn4
    _ = _ := by push_cast; rw [← hh, div_eq_mul_inv, one_div]; ring

lemma small_positive_for_ratio {R : ℝ} (hR : R < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ R ≤ 2*(1-ε)/(1+ε) := by
  let ε := min (1/2 : ℝ) ((2-R)/8)
  have he0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have he1 : ε ≤ 1/2 := min_le_left _ _
  have he2 : ε ≤ (2-R)/8 := min_le_right _ _
  refine ⟨ε,he0,by linarith,?_⟩
  have hx : R*ε ≤ 2*ε := mul_le_mul_of_nonneg_right hR.le he0.le
  apply (le_div_iff₀ (by linarith : (0:ℝ) < 1+ε)).2
  nlinarith only [hx,he2,he0]

end SelectionLeinster
