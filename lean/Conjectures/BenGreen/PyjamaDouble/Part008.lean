import Conjectures.BenGreen.PyjamaDouble.Part007

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)











namespace OMA.Port25

open Complex ComplexConjugate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma le_exp_self (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma log_le_self_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 :=
  Real.log_le_sub_one_of_pos hx

section

variable {c ε : ℝ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma a_ge_one (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ ε ^ (-c) :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1 (by linarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Y_eq (c ε : ℝ) : ηKL c ε ^ (-5 : ℝ) = (5 : ℝ) ^ (5 * ε ^ (-c)) := by
  unfold ηKL
  rw [← Real.rpow_mul (by norm_num)]
  ring_nf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma inv_η_le_Y (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / ηKL c ε ≤ ηKL c ε ^ (-5 : ℝ) := by
  have ha := a_ge_one hc hε hε1
  rw [Y_eq]
  unfold ηKL
  rw [Real.rpow_neg (by norm_num), one_div, inv_inv]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma one_le_Y (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1) : 1 ≤ ηKL c ε ^ (-5 : ℝ) := by
  rw [Y_eq]
  exact Real.one_le_rpow (by norm_num) (by have := a_ge_one hc hε hε1; linarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Y_le_exp (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ηKL c ε ^ (-5 : ℝ) ≤ Real.exp (20 * ε ^ (-c)) := by
  have ha := a_ge_one hc hε hε1
  rw [Y_eq, Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have h5 : Real.log 5 ≤ 4 := by linarith [log_le_self_sub_one (show (0:ℝ) < 5 by norm_num)]
  have h0 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma two_div_δ (c ε : ℝ) : 2 / δKL c ε = 2 * (13 : ℝ) ^ (c * ηKL c ε ^ (-5 : ℝ)) := by
  unfold δKL
  rw [Real.rpow_neg (by norm_num)]
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma thirteen_rpow_le {y : ℝ} (hy : 0 ≤ y) : (13 : ℝ) ^ y ≤ Real.exp (12 * y) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply Real.exp_le_exp.mpr
  have h13 : Real.log 13 ≤ 12 := by linarith [log_le_self_sub_one (show (0:ℝ) < 13 by norm_num)]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Gp_le_exp (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Gp c ε : ℝ) ≤ 91 * Real.exp (12 * (1 + c) * ηKL c ε ^ (-5 : ℝ) + 1 / ε) := by
  set Y := ηKL c ε ^ (-5 : ℝ) with hY
  have hY1 : 1 ≤ Y := one_le_Y hc hε hε1
  have hη := ηKL_pos c ε
  set E := Real.exp (12 * (1 + c) * Y + 1 / ε) with hE
  have hx0 : 0 ≤ 1 / ε := by positivity
  have hcY : 0 ≤ c * Y := by positivity
  have hexp_mono : ∀ t : ℝ, t ≤ 12 * (1 + c) * Y + 1 / ε → Real.exp t ≤ E := fun t ht =>
    Real.exp_le_exp.mpr ht
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  
  have t1 : 20 / ηKL c ε ≤ 20 * E := by
    have : 20 / ηKL c ε = 20 * (1 / ηKL c ε) := by ring
    rw [this]
    have h1 := inv_η_le_Y hc hε hε1
    have h2 : Y ≤ E := (le_exp_self Y).trans (hexp_mono Y (by nlinarith))
    rw [← hY] at h1
    nlinarith
  have t2 : 2 / δKL c ε ≤ 2 * E := by
    rw [two_div_δ, ← hY]
    have h1 := thirteen_rpow_le hcY
    have h2 : Real.exp (12 * (c * Y)) ≤ E := hexp_mono _ (by nlinarith)
    nlinarith
  have t3 : 1 / ε ≤ E := (le_exp_self _).trans (hexp_mono _ (by nlinarith))
  have t4 : c * Y ≤ E := (le_exp_self _).trans (hexp_mono _ (by nlinarith))
  have hX0 : X0 c ε ≤ 20 * E + 2 * E + E + E := by
    unfold X0
    have h20 : 0 ≤ 20 / ηKL c ε := by positivity
    have h2 : 0 ≤ 2 / δKL c ε := by have := δKL_pos c ε; positivity
    rw [← hY]
    apply max_le <;> apply max_le <;> linarith
  have hX00 : 0 ≤ X0 c ε := by
    unfold X0
    exact le_trans (by positivity) ((le_max_left _ _).trans (le_max_left _ _))
  have hG : (Gp c ε : ℝ) < X0 c ε + 67 := by
    unfold Gp
    push_cast
    have := Nat.ceil_lt_add_one hX00
    linarith
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem final_bound (hc : 0 ≤ c) (hε : 0 < ε)
    (hεA : ε ≤ 1 / (10 + Real.log (10000 * (1 + c)))) :
    (91 * Real.exp (12 * (1 + c) * ηKL c ε ^ (-5 : ℝ) + 1 / ε)) ^ 88 ≤
      Real.exp (Real.exp (ε ^ (-(c + 2)))) := by
  set A : ℝ := 10000 * (1 + c) with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  set Lg := Real.log A with hLg
  have hLg0 : 0 ≤ Lg := Real.log_nonneg hA1
  have hden : 0 < 10 + Lg := by linarith
  have hε1 : ε ≤ 1 := by
    have : 1 / (10 + Lg) ≤ 1 := by rw [div_le_one hden]; linarith
    linarith
  set x : ℝ := 1 / ε with hx
  have hxge : 10 + Lg ≤ x := by
    rw [hx]
    rw [le_div_iff₀ hε]
    rw [le_div_iff₀ hden] at hεA
    linarith
  have hx10 : 10 ≤ x := by linarith
  set a : ℝ := ε ^ (-c) with ha
  have ha1 : 1 ≤ a := a_ge_one hc hε hε1
  set Y := ηKL c ε ^ (-5 : ℝ) with hY
  have hY1 : 1 ≤ Y := one_le_Y hc hε hε1
  have hYe : Y ≤ Real.exp (20 * a) := Y_le_exp hc hε hε1
  
  have hexp_eq : ε ^ (-(c + 2)) = a * x ^ 2 := by
    rw [ha, hx, show -(c + 2) = -c + (-2 : ℝ) by ring, Real.rpow_add hε, Real.rpow_neg hε.le c,
      Real.rpow_neg hε.le 2, Real.rpow_two]
    field_simp
  
  have hpow : (91 * Real.exp (12 * (1 + c) * Y + x)) ^ 88 =
      Real.exp (88 * Real.log 91 + 88 * (12 * (1 + c) * Y + x)) := by
    have h91 : Real.exp (88 * Real.log 91) = 91 ^ 88 := by
      rw [show (88 : ℝ) * Real.log 91 = Real.log (91 ^ 88) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    have h2 : Real.exp (88 * (12 * (1 + c) * Y + x)) = Real.exp (12 * (1 + c) * Y + x) ^ 88 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [show Real.exp (88 * Real.log 91 + 88 * (12 * (1 + c) * Y + x)) =
        Real.exp (88 * Real.log 91) * Real.exp (88 * (12 * (1 + c) * Y + x)) from Real.exp_add _ _,
      h91, h2, mul_pow]
  rw [hpow, hexp_eq]
  apply Real.exp_le_exp.mpr
  
  have hlog91 : Real.log 91 ≤ 90 := by linarith [log_le_self_sub_one (show (0:ℝ) < 91 by norm_num)]
  have he20 : 1 ≤ Real.exp (20 * a) := Real.one_le_exp (by linarith)
  have hS : 88 * Real.log 91 + 88 * (12 * (1 + c) * Y + x) ≤ A * Real.exp (20 * a) * x := by
    have h1 : 88 * Real.log 91 ≤ 7920 * Real.exp (20 * a) * x := by
      have : (1 : ℝ) ≤ Real.exp (20 * a) * x := by nlinarith
      nlinarith
    have h2 : 88 * (12 * (1 + c) * Y) ≤ 1056 * (1 + c) * Real.exp (20 * a) * x := by
      have hc1 : 0 ≤ 1 + c := by linarith
      have : Y ≤ Real.exp (20 * a) * x := by nlinarith
      nlinarith
    have h3 : 88 * x ≤ 88 * Real.exp (20 * a) * x := by nlinarith
    rw [hA]
    nlinarith
  
  have hlogx : Real.log x ≤ x := by linarith [log_le_self_sub_one (show (0:ℝ) < x by linarith)]
  have hkey : Lg + 20 * a + Real.log x ≤ a * x ^ 2 := by
    have h1 : x ^ 2 - 20 ≤ a * (x ^ 2 - 20) := by
      have : 0 ≤ x ^ 2 - 20 := by nlinarith
      nlinarith
    have h2 : Lg + x ≤ x ^ 2 - 20 := by nlinarith
    nlinarith
  have hAx : A * Real.exp (20 * a) * x = Real.exp (Lg + 20 * a + Real.log x) := by
    rw [Real.exp_add, Real.exp_add, hLg, Real.exp_log (by linarith), Real.exp_log (by linarith)]
  calc 88 * Real.log 91 + 88 * (12 * (1 + c) * Y + x) ≤ A * Real.exp (20 * a) * x := hS
    _ = Real.exp (Lg + 20 * a + Real.log x) := hAx
    _ ≤ Real.exp (a * x ^ 2) := Real.exp_le_exp.mpr hkey

end


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem doubleExponentialBound_of_KL57 (h : KL57) : DoubleExponentialBound := by
  obtain ⟨c, hc, hKL⟩ := h
  have hA1 : (1 : ℝ) < 10000 * (1 + c) := by nlinarith
  have hLg : 0 < Real.log (10000 * (1 + c)) := Real.log_pos hA1
  refine ⟨c + 2, 1 / (10 + Real.log (10000 * (1 + c))), by positivity, ?_⟩
  rintro ε ⟨hε0, hεle⟩
  have hε1 : ε < 1 / 10 := by
    have : 1 / (10 + Real.log (10000 * (1 + c))) < 1 / 10 := by
      apply one_div_lt_one_div_of_lt (by norm_num); linarith
    linarith
  have hG := Gp_le_exp (c := c) hc.le hε0 (by linarith)
  have hG0 : (0 : ℝ) ≤ Gp c ε := by positivity
  calc (minCopies ε : ℝ) ≤ (Gp c ε : ℝ) ^ 88 := minCopies_le_G_pow hKL hc.le hε0 hε1
    _ ≤ (91 * Real.exp (12 * (1 + c) * ηKL c ε ^ (-5 : ℝ) + 1 / ε)) ^ 88 := by gcongr
    _ ≤ Real.exp (Real.exp (ε ^ (-(c + 2)))) := final_bound hc.le hε0 hεle

end OMA.Port25
