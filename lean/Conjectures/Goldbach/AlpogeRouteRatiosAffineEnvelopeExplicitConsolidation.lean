import Mathlib

namespace Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopeExplicitConsolidationAux

theorem main (θ C₀ C₁ B ω ε : ℝ) (hθ1 : θ ≤ 1) (hC0 : 0 < C₀) (hC1 : 0 < C₁)
    (hB : 0 ≤ B) (hω2 : ω ≤ 1/2) (hε : 0 ≤ ε) (q : ℕ) (hq : 3 ≤ q) :
    (C₀*(q : ℝ)^(1-ω+ε)*(1+100*Real.log (2*(q : ℝ)))^B)^(1-θ) *
      (C₁*(q : ℝ)^11*(4+400*Real.log (2*(q : ℝ)))^10)^θ *
      (max 1 (C₁*(q : ℝ)^11*(4+400*Real.log (2*(q : ℝ)))^10 /
        (C₀*(q : ℝ)^(1-ω+ε)*(1+100*Real.log (2*(q : ℝ)))^B)))^
        (Real.sqrt 2/Real.cosh (36*Real.pi*Real.log (2*(q : ℝ)))) ≤
      Real.exp 1 * max 1 (4^10*C₁/C₀) * C₀^(1-θ)*(4^10*C₁)^θ *
        (q : ℝ)^((1-θ)*(1-ω+ε)+11*θ) * (1+100*Real.log (2*(q : ℝ)))^((1-θ)*B+10*θ) := by
  have hQ : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  generalize (q : ℝ) = Q at hQ ⊢
  have hQ0 : 0 < Q := by linarith
  have hL : 1 ≤ Real.log (2 * Q) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hLQ : Real.log Q ≤ Real.log (2 * Q) := Real.log_le_log hQ0 (by linarith)
  generalize Real.log (2 * Q) = L at hL hLQ ⊢
  have ha : 0 ≤ 1 - ω + ε := by linarith
  have hP : (1 : ℝ) ≤ 1 + 100 * L := by linarith
  have h4 : (4 + 400 * L) = 4 * (1 + 100 * L) := by ring
  rw [h4]
  generalize hPdef : 1 + 100 * L = P at hP ⊢
  have hP0 : 0 < P := by linarith
  generalize 1 - ω + ε = a at ha ⊢
  have hQa : 0 < Q ^ a := Real.rpow_pos_of_pos hQ0 a
  have hPB : 0 < P ^ B := Real.rpow_pos_of_pos hP0 B
  have hQa1 : 1 ≤ Q ^ a := Real.one_le_rpow (by linarith) ha
  have hPB1 : 1 ≤ P ^ B := Real.one_le_rpow hP hB
  have hU : C₁ * Q ^ 11 * (4 * P) ^ 10 = (4 ^ 10 * C₁) * (Q ^ 11 * P ^ 10) := by ring
  rw [hU]
  have hK : 0 < 4 ^ 10 * C₁ := by positivity
  generalize 4 ^ 10 * C₁ = K at hK ⊢
  have hY1 : 1 ≤ Q ^ 11 * P ^ 10 := by
    have h1 : (1 : ℝ) ≤ Q ^ 11 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ P ^ 10 := one_le_pow₀ hP
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hY0 : 0 < Q ^ 11 * P ^ 10 := by linarith
  have e1 : (Q ^ a) ^ (1 - θ) = Q ^ (a * (1 - θ)) := (Real.rpow_mul hQ0.le _ _).symm
  have e2 : (Q ^ 11) ^ θ = Q ^ (11 * θ) := by
    rw [← Real.rpow_natCast Q 11, ← Real.rpow_mul hQ0.le]
    norm_num
  have e3 : (P ^ B) ^ (1 - θ) = P ^ (B * (1 - θ)) := (Real.rpow_mul hP0.le _ _).symm
  have e4 : (P ^ 10) ^ θ = P ^ (10 * θ) := by
    rw [← Real.rpow_natCast P 10, ← Real.rpow_mul hP0.le]
    norm_num
  have e5 : Q ^ ((1 - θ) * a + 11 * θ) = Q ^ (a * (1 - θ)) * Q ^ (11 * θ) := by
    rw [← Real.rpow_add hQ0]
    congr 1
    ring
  have e6 : P ^ ((1 - θ) * B + 10 * θ) = P ^ (B * (1 - θ)) * P ^ (10 * θ) := by
    rw [← Real.rpow_add hP0]
    congr 1
    ring
  have h1 : (C₀ * Q ^ a * P ^ B) ^ (1 - θ) * (K * (Q ^ 11 * P ^ 10)) ^ θ =
      C₀ ^ (1 - θ) * K ^ θ * Q ^ ((1 - θ) * a + 11 * θ) *
        P ^ ((1 - θ) * B + 10 * θ) := by
    rw [Real.mul_rpow (mul_nonneg hC0.le hQa.le) hPB.le, Real.mul_rpow hC0.le hQa.le,
      Real.mul_rpow hK.le hY0.le,
      Real.mul_rpow (pow_nonneg hQ0.le 11) (pow_nonneg hP0.le 10), e1, e2, e3, e4, e5, e6]
    ring
  have hκ0 : 0 ≤ Real.sqrt 2 / Real.cosh (36 * Real.pi * L) :=
    div_nonneg (Real.sqrt_nonneg 2) (Real.cosh_pos _).le
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcosh : 2022 * L ≤ Real.cosh (36 * Real.pi * L) := by
    have hpi := Real.pi_gt_three
    have hx : 108 * L ≤ 36 * Real.pi * L := by nlinarith
    have he1 : Real.exp (108 * L) ≤ Real.exp (36 * Real.pi * L) := Real.exp_le_exp.mpr hx
    have he2 : 1 + 108 * L + (108 * L) ^ 2 / 2 ≤ Real.exp (108 * L) :=
      Real.quadratic_le_exp_of_nonneg (by linarith)
    have he3 : 0 < Real.exp (-(36 * Real.pi * L)) := Real.exp_pos _
    have hL2 : L ≤ L ^ 2 := by nlinarith
    rw [Real.cosh_eq]
    nlinarith
  have hκ1 : Real.sqrt 2 / Real.cosh (36 * Real.pi * L) ≤ 1 := by
    rw [div_le_one (Real.cosh_pos _)]
    linarith
  have hlogQ0 : 0 ≤ Real.log Q := Real.log_nonneg (by linarith)
  have hlogP0 : 0 ≤ Real.log P := Real.log_nonneg hP
  have hlogP : Real.log P ≤ 100 * L := by
    have := Real.log_le_sub_one_of_pos hP0
    linarith
  have hlogY : Real.log (Q ^ 11 * P ^ 10) = 11 * Real.log Q + 10 * Real.log P := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hYκ : (Q ^ 11 * P ^ 10) ^ (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hY0, Real.exp_le_exp, hlogY, mul_div_assoc',
      div_le_one (Real.cosh_pos _)]
    have h5 : (11 * Real.log Q + 10 * Real.log P) * Real.sqrt 2 ≤ (1011 * L) * 2 :=
      mul_le_mul (by linarith) hs2 (Real.sqrt_nonneg 2) (by linarith)
    linarith
  have hM0 : 0 < K / C₀ := div_pos hK hC0
  have hmax1 : (1 : ℝ) ≤ max 1 (K / C₀) := le_max_left _ _
  have hmax0 : (0 : ℝ) ≤ max 1 (K / C₀) := by linarith
  have hUA : K * (Q ^ 11 * P ^ 10) / (C₀ * Q ^ a * P ^ B) ≤
      max 1 (K / C₀) * (Q ^ 11 * P ^ 10) := by
    have hden : 1 ≤ Q ^ a * P ^ B := one_le_mul_of_one_le_of_one_le hQa1 hPB1
    have e : K * (Q ^ 11 * P ^ 10) / (C₀ * Q ^ a * P ^ B) =
        (K / C₀) * ((Q ^ 11 * P ^ 10) / (Q ^ a * P ^ B)) := by
      rw [div_mul_div_comm, mul_assoc C₀]
    rw [e]
    have h6 : (Q ^ 11 * P ^ 10) / (Q ^ a * P ^ B) ≤ Q ^ 11 * P ^ 10 :=
      div_le_self hY0.le hden
    calc (K / C₀) * ((Q ^ 11 * P ^ 10) / (Q ^ a * P ^ B))
        ≤ (K / C₀) * (Q ^ 11 * P ^ 10) := mul_le_mul_of_nonneg_left h6 hM0.le
      _ ≤ max 1 (K / C₀) * (Q ^ 11 * P ^ 10) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hY0.le
  have hmax : max 1 (K * (Q ^ 11 * P ^ 10) / (C₀ * Q ^ a * P ^ B)) ≤
      max 1 (K / C₀) * (Q ^ 11 * P ^ 10) := by
    refine max_le ?_ hUA
    exact one_le_mul_of_one_le_of_one_le hmax1 hY1
  have h2 : (max 1 (K * (Q ^ 11 * P ^ 10) / (C₀ * Q ^ a * P ^ B))) ^
      (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) ≤
        Real.exp 1 * max 1 (K / C₀) := by
    have h7 : (max 1 (K / C₀)) ^ (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) ≤
        max 1 (K / C₀) := by
      have h8 := Real.rpow_le_rpow_of_exponent_le hmax1 hκ1
      rwa [Real.rpow_one] at h8
    calc (max 1 (K * (Q ^ 11 * P ^ 10) / (C₀ * Q ^ a * P ^ B))) ^
          (Real.sqrt 2 / Real.cosh (36 * Real.pi * L))
        ≤ (max 1 (K / C₀) * (Q ^ 11 * P ^ 10)) ^
          (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) :=
          Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) hmax hκ0
      _ = (max 1 (K / C₀)) ^ (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) *
            (Q ^ 11 * P ^ 10) ^ (Real.sqrt 2 / Real.cosh (36 * Real.pi * L)) :=
          Real.mul_rpow hmax0 hY0.le
      _ ≤ max 1 (K / C₀) * Real.exp 1 :=
          mul_le_mul h7 hYκ (Real.rpow_nonneg hY0.le _) hmax0
      _ = Real.exp 1 * max 1 (K / C₀) := mul_comm _ _
  rw [h1]
  refine le_trans (mul_le_mul_of_nonneg_left h2 ?_) (le_of_eq ?_)
  · positivity
  · ring

end Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopeExplicitConsolidationAux


theorem Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopeExplicitConsolidation : (by
  exact
    ∀ (θ C₀ C₁ B ω ε : ℝ), 0 ≤ θ → θ ≤ 1 → 0 < C₀ → 0 < C₁ →
    0 ≤ B → 0 < ω → ω ≤ 1/2 → 0 ≤ ε →
    let A := fun (q : ℕ) (L : ℝ) => C₀*(q : ℝ)^(1-ω+ε)*(1+100*L)^B
    let U := fun (q : ℕ) (L : ℝ) => C₁*(q : ℝ)^11*(4+400*L)^10
    let s := (1-θ)*(1-ω+ε)+11*θ
    let b := (1-θ)*B+10*θ
    let D := Real.exp 1 * max 1 (4^10*C₁/C₀) * C₀^(1-θ)*(4^10*C₁)^θ
    1/2 ≤ s ∧ 0 ≤ b ∧ ∀ q : ℕ, 3 ≤ q →
      let L := Real.log (2*(q : ℝ))
      (A q L)^(1-θ)*(U q L)^θ *
        (max 1 (U q L/A q L))^(Real.sqrt 2/Real.cosh (36*Real.pi*L)) ≤
          D*(q : ℝ)^s*(1+100*L)^b) := by
  intro θ C₀ C₁ B ω ε hθ0 hθ1 hC0 hC1 hB hω hω2 hε
  intro A U s b D
  refine ⟨?_, ?_, ?_⟩
  · show (1 : ℝ) / 2 ≤ (1 - θ) * (1 - ω + ε) + 11 * θ
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) (show (0 : ℝ) ≤ 1 - ω + ε - 1 / 2 by linarith)]
  · show (0 : ℝ) ≤ (1 - θ) * B + 10 * θ
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ1) hB]
  · intro q hq L
    exact Conjectures.Goldbach.AlpogeRouteRatiosAffineEnvelopeExplicitConsolidationAux.main
      θ C₀ C₁ B ω ε hθ1 hC0 hC1 hB hω2 hε q hq
