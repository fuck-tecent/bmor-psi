import Mathlib

open Real
noncomputable section
namespace GoldbachPowers113.Endpoint

/-- Algebraic interpolation of (10.5) and (10.6) with both coefficient supports rough.
The two fractional powers of the support's logarithmic saving cost at most exp(2ζd). -/
theorem normalized_pair_bound
    {L θ X DY C ζ F K K' B s f e t d : ℝ}
    (hL : 1 ≤ L) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hlog : Real.log L * θ ≤ d)
    (hX : 0 < X) (hD : 0 < DY) (hDY : DY^θ ≤ B)
    (hζ : 0 ≤ ζ) (hK : 1 ≤ K) (hK' : 1 ≤ K')
    (hs : 0 ≤ s) (he : 0 ≤ e) (ht : 0 ≤ t)
    (henergy : e ≤ K*X*L^(4*C-2*ζ)*s)
    (htrace : t ≤ K'*X*L^(-F/θ))
    (hpair : f ≤ (1040*DY*L^(4*C))^θ * (e^(1-θ)*t^θ)) :
    f ≤ (1040*B*K*K'*Real.exp (2*ζ*d))*X*L^(4*C-2*ζ-F)*s^(1-θ) := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hk := (zero_lt_one.trans_le hK).le
  have hk' := (zero_lt_one.trans_le hK').le
  have hB : 0 ≤ B := (Real.rpow_nonneg hD.le _).trans hDY
  have hq : 0 ≤ 1-θ := sub_nonneg.mpr hθ1
  have hlogpow : L^(2*ζ*θ) ≤ Real.exp (2*ζ*d) := by
    rw [Real.rpow_def_of_pos hLp]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hζ)]
  have hKpow : K^(1-θ) ≤ K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK (show 1-θ ≤ 1 by linarith)
  have hK'pow : K'^θ ≤ K' := by simpa using Real.rpow_le_rpow_of_exponent_le hK' hθ1
  have h1040 : (1040:ℝ)^θ ≤ 1040 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1040) hθ1
  have hx : X^(1-θ)*X^θ = X := by rw [← Real.rpow_add hX,sub_add_cancel,Real.rpow_one]
  have hL_eq : (L^(4*C))^θ*(L^(4*C-2*ζ))^(1-θ)*(L^(-F/θ))^θ =
      L^(4*C-2*ζ-F)*L^(2*ζ*θ) := by
    rw [← Real.rpow_mul hLp.le,← Real.rpow_mul hLp.le,← Real.rpow_mul hLp.le,
      ← Real.rpow_add hLp,← Real.rpow_add hLp,← Real.rpow_add hLp]
    congr 1
    field_simp [hθ.ne']; ring
  calc
    f ≤ (1040*DY*L^(4*C))^θ * ((K*X*L^(4*C-2*ζ)*s)^(1-θ)*(K'*X*L^(-F/θ))^θ) := by
      apply hpair.trans
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_rpow he henergy hq) (Real.rpow_le_rpow ht htrace hθ.le)
          (Real.rpow_nonneg ht _) (Real.rpow_nonneg (by positivity) _)) (Real.rpow_nonneg (by positivity) _)
    _ = ((1040:ℝ)^θ*DY^θ*K^(1-θ)*K'^θ*L^(2*ζ*θ))*X*L^(4*C-2*ζ-F)*s^(1-θ) := by
      simp only [Real.mul_rpow (by positivity : 0 ≤ 1040*DY) (Real.rpow_nonneg hLp.le _),
        Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1040) hD.le,
        Real.mul_rpow (by positivity : 0 ≤ K*X*L^(4*C-2*ζ)) hs,
        Real.mul_rpow (mul_nonneg hk hX.le) (Real.rpow_nonneg hLp.le _),
        Real.mul_rpow hk hX.le,Real.mul_rpow (mul_nonneg hk' hX.le) (Real.rpow_nonneg hLp.le _),
        Real.mul_rpow hk' hX.le]
      calc _ = ((1040:ℝ)^θ*DY^θ*K^(1-θ)*K'^θ)*(X^(1-θ)*X^θ)*
          ((L^(4*C))^θ*(L^(4*C-2*ζ))^(1-θ)*(L^(-F/θ))^θ)*s^(1-θ) := by ring
           _ = _ := by rw [hx,hL_eq]; ring
    _ ≤ _ := by gcongr

end GoldbachPowers113.Endpoint
