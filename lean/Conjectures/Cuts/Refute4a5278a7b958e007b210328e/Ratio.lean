import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open Real

noncomputable section
namespace Shift18

private def distArg (x : ℝ) := π / 2 * (1 - |x|/a)

private theorem g_as_sin {x : ℝ} (hx : |x| ≤ a) :
    g x = Real.sin (distArg x)^2 := by
  rw [←g_abs, g_inside (by simpa), distArg,
    show π / 2 * (1 - |x| / a) = π/2 - π*(|x|/a)/2 by ring, Real.sin_pi_div_two_sub]

private theorem arg_bound {x : ℝ} (hx : |x| ≤ a) : 0 ≤ distArg x ∧ distArg x ≤ π/2 :=
  ⟨mul_nonneg pi_div_two_pos.le (sub_nonneg.mpr ((div_le_one a_pos).mpr hx)),
    mul_le_of_le_one_right pi_div_two_pos.le (sub_le_self _ (div_nonneg (abs_nonneg _) a_pos.le))⟩

private theorem comp_sin {x y : ℝ} (hx : 0≤x ∧ x≤π/2) (hy : 0≤y ∧ y≤π/2)
    (hxy : 5/7 * x ≤ y) : 1/2*(sin x)^2 ≤ (sin y)^2 := by
  have h₀ : 5/7*sin x ≤ sin (5/7*x) := by
    have h := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_refl 0,pi_pos.le⟩
      (show x ∈ Set.Icc 0 π from ⟨hx.1,by linarith [hx.2,pi_pos]⟩)
      (show 0 ≤ (2:ℝ)/7 by norm_num) (show 0 ≤ (5:ℝ)/7 by norm_num) (by norm_num)
    simpa using h
  have h₁ : 5/7*sin x ≤ sin y := h₀.trans
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,pi_pos]) hy.2 hxy)
  have h₂ := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,pi_pos])
  nlinarith [sq_le_sq₀ (show 0≤5/7*sin x by positivity)
    (show 0≤ sin y by linarith) |>.mpr h₁]

theorem g_ratio {u v : ℝ} (hu : |u|≤81/100*a) (hv : |u-v|≤a/20) :
    1/2*g u ≤ g v ∧ g v ≤ 2*g u := by
  have h := abs_le.mp (abs_abs_sub_abs_le u v)
  have h₁ : |u|≤a := by linarith [a_pos]
  have h₂ : |v|≤a := by linarith [a_pos,h.1]
  have h₃ : 5/7 * distArg u ≤ distArg v := by
    unfold distArg
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pi_div_two_pos.le
    have := a_pos
    field_simp
    linarith [h.1]
  have h₄ : 5/7 * distArg v ≤ distArg u := by
    unfold distArg
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ pi_div_two_pos.le
    have := a_pos
    field_simp
    linarith [h.2]
  rw [g_as_sin h₁,g_as_sin h₂]
  exact ⟨comp_sin (arg_bound h₁) (arg_bound h₂) h₃,
    by linarith [comp_sin (arg_bound h₂) (arg_bound h₁) h₄]⟩

private theorem edge_gain {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    3/2 * (sin x)^2 ≤ (sin (x+π/20))^2 := by
  have hs := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_gt_three])
  have hs' : sin x ≤ 1/2 := (sin_le hx).trans hx'
  have hc : 7/8 ≤ cos x := by
    have ht := one_sub_sq_div_two_le_cos (x:=x)
    nlinarith
  have hp : 3/20 ≤ π/20 := by linarith [pi_gt_three]
  have hp' : π/20 ≤ 16/100 := by linarith [Real.pi_lt_d2]
  have ht : 98/100 ≤ cos (π/20) := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=π/20)]
  have hv : 149/1000 ≤ sin (π/20) := by
    have hc' := sin_ge_sub_cube (show 0 ≤ π/20 by linarith)
    have hc'' : (π/20)^3 ≤ (16/100:ℝ)^3 :=
      pow_le_pow_left₀ (by linarith) hp' _
    linarith
  have h' : 123/100 * sin x ≤ sin (x+π/20) := by
    rw [sin_add]
    linarith [mul_le_mul_of_nonneg_left ht hs, mul_le_mul hc hv (by norm_num) (by linarith)]
  nlinarith [sq_le_sq₀ (show 0≤123/100*sin x by positivity)
    (show 0≤ sin (x+π/20) by linarith) |>.mpr h']

theorem g_incr {u : ℝ} (hu : 69/100*a ≤ u) (hv : u ≤ a) :
    3/2*g u ≤ g (u-a/10) := by
  have hn : 0 ≤ u := by linarith [a_pos]
  have hn' : 0 ≤ u - a/10 := by linarith [a_pos]
  have hu' : |u| ≤ a := by rwa [abs_of_nonneg hn]
  have hv' : |u-a/10| ≤ a := by rw [abs_of_nonneg hn']; linarith [a_pos]
  have he : distArg (u-a/10) = distArg u + π/20 := by
    simp only [distArg,abs_of_nonneg hn',abs_of_nonneg hn]
    have := a_pos
    field_simp
    ring
  have hc : distArg u ≤ 1/2 := by
    have h₁ : 1 - |u| / a ≤ 31/100 := by
      rw [abs_of_nonneg hn]
      have := (le_div_iff₀ a_pos).mpr hu
      linarith
    exact (mul_le_mul_of_nonneg_left h₁ pi_div_two_pos.le).trans (by linarith [Real.pi_lt_d2])
  rw [g_as_sin hu',g_as_sin hv',he]
  exact edge_gain (arg_bound hu').1 hc

end Shift18
