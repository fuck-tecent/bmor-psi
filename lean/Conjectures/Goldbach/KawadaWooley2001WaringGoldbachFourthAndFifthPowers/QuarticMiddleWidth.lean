import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevEnvelope

noncomputable section
namespace KawadaWooley.QuarticOuterArcs

/-- Narrow positive offset where the cubic kernel and both rational quartic
approximations hold together up to q=P^(3/4). -/
def middleWidth (P : ℝ) (q : ℕ) := 1/(100*P^3*(q:ℝ)^(1/4:ℝ))

theorem middle_width_bounds {P H Y Z : ℝ} {q : ℕ} (hP : 1≤P) (hq : 0<q)
    (hQ : (q:ℝ)≤P^(3/4:ℝ)) (hH : H≤P^(7/16:ℝ))
    (hY : 0≤Y) (hY' : Y≤P^(13/16:ℝ)) (hZ : 0≤Z) (hZ' : Z≤P^(13/16:ℝ)) :
    0 ≤ middleWidth P q ∧ middleWidth P q≤1/(100*P^3) ∧
    middleWidth P q*H*P^2*q≤1/100 ∧ middleWidth P q*Y^3*q≤1/64 ∧
    middleWidth P q*Z^3*q≤1/64 ∧ middleWidth P q≤1/(q:ℝ)^2 := by
  have hp := zero_lt_one.trans_le hP
  have hqr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1≤(q:ℝ) := by exact_mod_cast hq
  have hq4 := Real.one_le_rpow hq1 (by norm_num : (0:ℝ)≤1/4)
  have hqt := Real.rpow_pos_of_pos hqr (1/4:ℝ)
  have hpow : (q:ℝ)^(3/4:ℝ) ≤ P^(9/16:ℝ) := by
    calc _ ≤ (P^(3/4:ℝ))^(3/4:ℝ) := Real.rpow_le_rpow hqr.le hQ (by norm_num)
         _ = _ := by rw [←Real.rpow_mul hp.le];norm_num
  have hcancel : (q:ℝ)/(q:ℝ)^(1/4:ℝ)=(q:ℝ)^(3/4:ℝ) := by
    rw [show (3/4:ℝ)=1-1/4 by norm_num,Real.rpow_sub hqr,Real.rpow_one]
  have hHq : H*(q:ℝ)^(3/4:ℝ)≤P := by
    apply (mul_le_mul hH hpow (Real.rpow_nonneg hqr.le _) (Real.rpow_nonneg hp.le _)).trans_eq
    rw [←Real.rpow_add hp];norm_num
  have hV (V : ℝ) (hV : 0≤V) (hV' : V≤P^(13/16:ℝ)) : middleWidth P q*V^3*q ≤ 1/64 := by
    have h₁ := mul_le_mul (pow_le_pow_left₀ hV hV' 3) hpow (Real.rpow_nonneg hqr.le _) (by positivity)
    have h₂ : (P^(13/16:ℝ))^3*P^(9/16:ℝ)=P^3 := by
      rw [←Real.rpow_natCast (P^(13/16:ℝ)) 3,←Real.rpow_mul hp.le,←Real.rpow_add hp];norm_num
    rw [h₂,←hcancel] at h₁
    dsimp only [middleWidth]
    field_simp at h₁ ⊢
    nlinarith only [h₁,mul_nonneg (show 0≤P^3 by positivity) hqt.le]
  have hqP : (q:ℝ)≤P := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hP (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _))
  refine ⟨by unfold middleWidth;positivity,?_,?_,hV Y hY hY',hV Z hZ hZ',?_⟩
  · unfold middleWidth
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) hq4
  · rw [←hcancel] at hHq
    unfold middleWidth
    field_simp at hHq ⊢
    exact hHq
  · unfold middleWidth
    apply one_div_le_one_div_of_le (by positivity)
    calc (q:ℝ)^2 ≤ P^2 := pow_le_pow_left₀ hqr.le hqP 2
         _ ≤ 100*P^3 := by nlinarith [mul_le_mul_of_nonneg_right hP (sq_nonneg P),sq_nonneg P]
         _ ≤ _ := le_mul_of_one_le_right (by positivity) hq4
end KawadaWooley.QuarticOuterArcs
