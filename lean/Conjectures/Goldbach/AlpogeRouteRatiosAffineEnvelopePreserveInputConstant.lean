import Mathlib

theorem Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopePreserveInputConstant : (by
  exact
    ∀ (θ C₀ C₁ B ω ε : ℝ), 0 ≤ θ → θ ≤ 1 → 0 < C₀ → 0 < C₁ →
    0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 ≤ ε →
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * (max 1 (4^10*C₁/C₀))^(Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)) * C₀^(1-θ)*(4^10*C₁)^θ
    1/2 ≤ s ∧ 0 ≤ b ∧ ∀ q : ℕ, 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      (A q L)^(1-θ)*(U q L)^θ *
        (max 1 (U q L/A q L))^(Real.sqrt 2/Real.cosh (36*Real.pi*L)) ≤
          D*(q : ℝ)^s*(1+100*L)^b) := by
  intro θ C₀ C₁ B ω ε hθ hθ' h₀ h₁ hB hω hω' hε
  dsimp only
  have he : (1:ℝ)/2 ≤ 1-ω+ε := by linarith
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ') (sub_nonneg.mpr he)]
  intro q hq
  let Q : ℝ := q
  let L := Real.log (2*Q)
  let x := 1+100*L
  let e := 1-ω+ε
  let K := max 1 (4^10*C₁/C₀)
  let t := Real.sqrt 2/Real.cosh (36*Real.pi*L)
  let t₀ := Real.sqrt 2/Real.cosh (36*Real.pi*Real.log 6)
  have hQ : 3 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQp : 0 < Q := by linarith
  have hl6 : 1 ≤ Real.log 6 := (Real.le_log_iff_exp_le (by norm_num)).2
    (le_trans Real.exp_one_lt_three.le (by norm_num))
  have hL6 : Real.log 6 ≤ L := Real.log_le_log (by norm_num) (by dsimp [Q] at hQ ⊢; linarith)
  have hL : 1 ≤ L := hl6.trans hL6
  have hL0 : 0 ≤ L := by linarith
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hxp : 0 < x := by linarith
  have hK : 1 ≤ K := le_max_left _ _
  have hJ : 1 ≤ Q^11*x^10 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : 1 ≤ Q)) (one_le_pow₀ hx)
  have hA : C₀ ≤ C₀*Q^e*x^B := by
    calc C₀ ≤ C₀*Q^e := le_mul_of_one_le_right h₀.le (Real.one_le_rpow (by linarith) (by dsimp [e]; linarith))
         _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx hB)
  have hupper : 4+400*L = 4*x := by dsimp [x]; ring
  have hratio : max 1 (C₁*Q^11*(4*x)^10/(C₀*Q^e*x^B)) ≤ K*(Q^11*x^10) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hK hJ) ?_
    apply (div_le_iff₀ (h₀.trans_le hA)).2
    calc C₁*Q^11*(4*x)^10 = (4^10*C₁/C₀)*(Q^11*x^10)*C₀ := by field_simp
         _ ≤ K*(Q^11*x^10)*C₀ := by gcongr; exact le_max_right _ _
         _ ≤ _ := mul_le_mul_of_nonneg_left hA (by have := hK; positivity)
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le
  have htt : t ≤ t₀ := by
    apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.cosh_pos _)
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ 36*Real.pi*Real.log 6),
        abs_of_nonneg (by positivity : 0 ≤ 36*Real.pi*L)]
    exact mul_le_mul_of_nonneg_left hL6 (by positivity)
  have hdecay : (Q^11*x^10)^t ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by positivity), Real.exp_le_exp, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hlogQ : Real.log Q ≤ L := Real.log_le_log hQp (by linarith)
    have hlogx : Real.log x ≤ 100*L := by have := Real.log_le_sub_one_of_pos hxp; dsimp [x] at *; linarith
    have hlog : (11:ℝ)*Real.log Q + 10*Real.log x ≤ 1011*L := by linarith
    have hsqrt : Real.sqrt 2 ≤ 2 := by norm_num
    have hpi : 3 ≤ Real.pi := Real.pi_gt_three.le
    have harg : 54*L ≤ 18*Real.pi*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (show 0 ≤ L by linarith)]
    have hsinh := Real.self_le_sinh_iff.mpr (show 0 ≤ 18*Real.pi*L by linarith)
    have hbig : 2022*L ≤ Real.cosh (36*Real.pi*L) := by
      rw [show 36*Real.pi*L = 2*(18*Real.pi*L) by ring, Real.cosh_two_mul]
      nlinarith [sq_nonneg (Real.cosh (18*Real.pi*L)),
        mul_self_le_mul_self (show 0 ≤ 54*L by linarith) (harg.trans hsinh),
        mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L by linarith)]
    dsimp only [t]
    rw [← mul_div_assoc, div_le_iff₀ (Real.cosh_pos _), one_mul]
    calc _ ≤ (1011*L)*Real.sqrt 2 := mul_le_mul_of_nonneg_right hlog (Real.sqrt_nonneg _)
         _ ≤ (1011*L)*2 := mul_le_mul_of_nonneg_left hsqrt (by linarith)
         _ ≤ _ := by linarith
  have hcor : (max 1 (C₁*Q^11*(4*x)^10/(C₀*Q^e*x^B)))^t ≤ Real.exp 1 * K^t₀ := by
    calc _ ≤ (K*(Q^11*x^10))^t := Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hratio ht
         _ = K^t*(Q^11*x^10)^t := Real.mul_rpow (by linarith) (by positivity)
         _ ≤ K^t₀*Real.exp 1 := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK htt) hdecay
              (by positivity) (Real.rpow_nonneg (by linarith) _)
         _ = _ := mul_comm _ _
  change (C₀*Q^e*x^B)^(1-θ)*(C₁*Q^11*(4+400*L)^10)^θ *
      (max 1 (C₁*Q^11*(4+400*L)^10/(C₀*Q^e*x^B)))^t ≤
      Real.exp 1*K^t₀*C₀^(1-θ)*(4^10*C₁)^θ*Q^((1-θ)*e+11*θ)*x^((1-θ)*B+10*θ)
  rw [hupper]
  calc _ ≤ (C₀*Q^e*x^B)^(1-θ)*(C₁*Q^11*(4*x)^10)^θ*(Real.exp 1*K^t₀) :=
           mul_le_mul_of_nonneg_left hcor (by positivity)
       _ = _ := by
         rw [show C₁*Q^11*(4*x)^10 = (4^10*C₁)*Q^(11:ℝ)*x^(10:ℝ) by norm_num; ring]
         simp only [Real.mul_rpow (by positivity : 0 ≤ C₀*Q^e) (by positivity : 0 ≤ x^B),
           Real.mul_rpow h₀.le (by positivity : 0 ≤ Q^e),
           Real.mul_rpow (by positivity : 0 ≤ (4^10*C₁)*Q^(11:ℝ)) (by positivity : 0 ≤ x^(10:ℝ)),
           Real.mul_rpow (by positivity : 0 ≤ 4^10*C₁) (by positivity : 0 ≤ Q^(11:ℝ)),
           ← Real.rpow_mul hQp.le, ← Real.rpow_mul hxp.le, Real.rpow_add hQp, Real.rpow_add hxp]
         rw [mul_comm (1-θ) e, mul_comm (1-θ) B]
         ring
