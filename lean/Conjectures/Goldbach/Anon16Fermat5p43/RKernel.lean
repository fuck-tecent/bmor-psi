import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
/- Scale 24 for the half-plane bound, adapted from Anon16Fermat5p29.Part2HalfPlane. -/
noncomputable section
namespace Fermat543.Bounds
open Fermat529.HalfPlane Complex Metric

def kernelR (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((z - 1) / z) * (F z - G z) - 1 / z) / ((F z + 24) * (G z + 24))

lemma shiftR {u : ℂ} (hu : 0 < u.re) : 24 ≤ ‖u + 24‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num
  linarith

lemma shift_neR {u : ℂ} (hu : 0 < u.re) : u + 24 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 24).trans_le (shiftR hu))

lemma separationR {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    24 * ‖u - v‖ ≤ ‖u + 24‖ * ‖v + 24‖ := by
  have ha : ‖u - 24‖ ≤ ‖u + 24‖ := by
    simpa using cayley hu (show (0 : ℝ) < 24 by norm_num)
  have hb : ‖v - 24‖ ≤ ‖v + 24‖ := by
    simpa using cayley hv (show (0 : ℝ) < 24 by norm_num)
  have he := norm_sub_le ((u-24)*(v+24)) ((v-24)*(u+24))
  rw [show (u-24)*(v+24)-(v-24)*(u+24) = 48*(u-v) by ring,
    norm_mul,norm_mul,norm_mul] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v+24)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (u+24))]

lemma kernel_boundR {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : ‖kernelR F G z‖ ≤ 26 / 576 := by
  have hu := (hf z hz).2
  have hv := (hg z hz).2
  have hp := mul_le_mul (shiftR hu) (shiftR hv) (by norm_num) (norm_nonneg _)
  have h1 : ‖1 / z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have h := hz.trans_le (re_le_norm z)
    rw [div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  unfold kernelR
  rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h2 := mul_le_of_le_one_left (norm_nonneg (F z - G z)) (blaschke hz)
  linarith [separationR hu hv]

lemma kernel_diffR {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ (kernelR F G) z := by
  obtain ⟨hf',hu⟩ := hf z hz
  obtain ⟨hg',hv⟩ := hg z hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have he := mul_ne_zero (shift_neR hu) (shift_neR hv)
  unfold kernelR
  fun_prop (disch := assumption)


set_option maxHeartbeats 800000 in
theorem poleNR {n : ℕ} (hn : 0 < n) {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : 26 / 576 * (24 + 3/5*(u+v))^2 < Real.sqrt n)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log (n:ℝ) * x) * ‖kernelR F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernelR
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shiftR (hf x hz).2) (shiftR (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke hz))
  have hh := transfer (Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ (n:ℝ)))
    (kernel_diffR hf hg) (kernel_boundR hf hg) ht
  rw [Real.exp_half,Real.exp_log (by exact_mod_cast hn : (0:ℝ) < (n:ℝ))] at hh
  have hv' : ‖kernelR F G 1‖ = 1 / (‖F 1 + 24‖ * ‖G 1 + 24‖) := by
    simp [kernelR]
  have hp := mul_le_mul (shiftR (hf 1 (by norm_num)).2)
    (shiftR (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh

  have hsum : ‖F 1 + 24‖ + ‖G 1 + 24‖ ≤ 2 * (24 + 3/5*(u+v)) := by
    have ha := norm_add_le (F 1) 24
    have hb := norm_add_le (G 1) 24
    norm_num at ha hb
    linarith [harnack6 hf hu, harnack6 hg hv]
  have hprod : ‖F 1 + 24‖ * ‖G 1 + 24‖ ≤ (24 + 3/5*(u+v))^2 := by
    nlinarith [sq_nonneg (‖F 1 + 24‖ - ‖G 1 + 24‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  linarith


end Fermat543.Bounds
end
