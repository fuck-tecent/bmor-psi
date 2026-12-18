import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Defs

open MeasureTheory Set Real

noncomputable section
namespace Shift18

theorem a_bounds : 5 ≤ a ∧ a ≤ 6 := by
  have hh := Real.sq_sqrt (show 0 ≤ 2*Real.pi by positivity)
  have hn := Real.sqrt_nonneg (2*Real.pi)
  unfold a
  constructor <;> nlinarith [Real.pi_gt_d2, Real.pi_lt_four]

theorem a_pos : 0 < a := by linarith [a_bounds.1]

theorem e_cont : Continuous e := by unfold e; fun_prop

theorem e_norm (u : ℝ) : ‖e u‖ = 1 := by
  simp [e, Complex.norm_exp]

theorem F_cont (K : ℕ) : Continuous (F K) := by
  apply continuous_finsetSum
  intro i hi
  have hi' : (i:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
  exact (continuous_const_cpow' hi').comp (by fun_prop)

theorem g_even (u : ℝ) : g (-u) = g u := by simp [g, neg_div]

theorem g_inside {u : ℝ} (h : |u| ≤ a) : g u = (Real.cos (Real.pi*(u/a)/2))^2 := by
  have h₁ : |u/a| ≤ 1 := by
    rw [abs_div,abs_of_pos a_pos,div_le_iff₀ a_pos, one_mul]
    exact h
  simp [g, h₁]

theorem g_abs (u : ℝ) : g |u| = g u := by
  rcases le_total 0 u with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, g_even]

theorem g_zero {u : ℝ} (hu : a ≤ |u|) : g u = 0 := by
  rcases eq_or_lt_of_le hu with he | ht
  · rw [← g_abs, ← he, g_inside (abs_of_pos a_pos).le]
    simp [div_self a_pos.ne']
  · have h₁ : ¬ |u/a| ≤ 1 := by
      rw [abs_div,abs_of_pos a_pos,div_le_iff₀ a_pos,one_mul]
      exact ht.not_ge
    simp [g,h₁]

def halfwin (u : ℝ) : ℝ := Real.cos (Real.pi * min (|u|/a) 1 /2)

theorem g_half (u : ℝ) : g u = halfwin u ^ 2 := by
  rcases le_total |u| a with hu | hu
  · rw [← g_abs,g_inside (by simpa), halfwin, min_eq_left ((div_le_one a_pos).mpr hu)]
  · rw [g_zero hu, halfwin, min_eq_right ((one_le_div a_pos).mpr hu)]
    simp

theorem g_cont : Continuous g := by
  simp_rw [show g = fun u => halfwin u ^ 2 from funext g_half, halfwin]
  fun_prop

theorem g_range (u : ℝ) : 0 ≤ g u ∧ g u ≤ 1 := by
  rw [g_half, halfwin]
  exact ⟨sq_nonneg _, Real.cos_sq_le_one _⟩

private theorem edge_sin (x : ℝ) (hx : |x| ≤ a) :
    g x = Real.sin (Real.pi / 2 * (1 - |x| / a)) ^ 2 := by
  rw [←g_abs, g_inside (by simpa),
    show π / 2 * (1 - |x| / a) = π/2 - π*(|x|/a)/2 by ring,
    Real.sin_pi_div_two_sub]

theorem g_lower {u : ℝ} (hu : |u| ≤ 4) : 1/100 ≤ g u := by
  have ha := a_bounds.1
  have h₁ : 1/5 ≤ 1 - |u|/a := by
    have h₂ : |u|/a ≤ 4/5 := (div_le_iff₀ a_pos).mpr (by linarith)
    linarith
  have h₂ := Real.le_sin_mul (show 0 ≤ 1-|u|/a by linarith)
    (show 1-|u|/a ≤ 1 by have := a_pos; simp [div_nonneg (abs_nonneg u) this.le])
  rw [edge_sin _ (by linarith)]
  nlinarith

theorem wave_int (μ : ℝ → ℝ) (c ω : ℝ) (_h : Continuous μ) :
    wave μ c ω = ∫ x in (-a)..a,
      (((Real.cos (Real.pi*(x/a)/2))^2 * μ (x+c):ℝ):ℂ)*e (ω*x) := by
  rw [wave, ←integral_add_right_eq_self _ c, intervalIntegral.integral_of_le (by linarith [a_pos]),
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)), ←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [add_sub_cancel_right]
  by_cases h : x ∈ Icc (-a) a
  · rw [indicator_of_mem h, g_inside (abs_le.mpr h)]
  · rw [indicator_of_notMem h, g_zero (le_of_not_ge fun k => h (abs_le.mp k))]
    simp

end Shift18
