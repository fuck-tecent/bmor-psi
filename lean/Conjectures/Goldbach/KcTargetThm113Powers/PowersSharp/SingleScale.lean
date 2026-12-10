import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SpectralShells

open Finset KcThm26 KcThm26.MinRed
noncomputable section
namespace GoldbachPowers113.Endpoint

theorem sharp_single_scale {L C Cβ ζ F E γ K K₂ K₄ : ℝ} {D Y M B R k : ℕ}
    {V s e : ℝ} {pairA T_R avgM : ℂ}
    (hL : 1 < L) (hK : 1 ≤ K) (hK₂ : 0 < K₂) (hK₄ : 0 < K₄)
    (hCβ : Cβ=2*C) (hF : F=E+4*C-2*ζ) (hζ : 0 ≤ ζ)
    (hD : 0 < D) (hY : 0 < Y) (hM : 0 < M) (hB : 0 < B) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (he : 0 ≤ e)
    (hDY : ((D:ℝ)*Y)^(1/(2*(R:ℝ))) ≤ Real.exp (9*(k:ℝ)))
    (hlog : Real.log L*(1/(2*(R:ℝ))) ≤ γ⁻¹)
    (hV : 0 ≤ V) (hVhi : V ≤ 6^k)
    (hpair : ‖pairA‖ ≤ (1040*(D:ℝ)*Y*L^(2*Cβ))^(1/(2*(R:ℝ))) *
      (e^(1-1/(2*(R:ℝ)))*‖T_R‖^(1/(2*(R:ℝ)))))
    (henergy : e ≤ K*((D:ℝ)*Y*M*B)*L^(2*Cβ-2*ζ)*s)
    (htrans : ‖T_R/(((D:ℝ)*(Y:ℝ)*(M:ℝ)*(B:ℝ)):ℂ)-avgM‖ ≤ K₂*L^(-(2*(R:ℝ))*F))
    (havg : ‖avgM‖ ≤ 15*(K₄*L^(-(2*(R:ℝ))*F))) :
    ‖((V^2/(D:ℝ):ℝ):ℂ)*pairA‖ ≤
      ((6:ℝ)^k)^2*(1040*Real.exp (9*(k:ℝ))*K*(K₂+15*K₄+1)*Real.exp (2*ζ*γ⁻¹)) *
        ((M:ℝ)*B)*Y/L^E*s^(1-1/(2*(R:ℝ))) := by
  let X : ℝ := (D:ℝ)*Y*M*B
  let θ : ℝ := 1/(2*(R:ℝ))
  have hX : 0 < X := by dsimp [X]; positivity
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul] at htrans
  have htr := normalized_trace hX T_R avgM L htrans havg
  have ht : ‖T_R‖ ≤ (K₂+15*K₄+1)*X*L^(-F/θ) := by
    have hexp : -F/θ = -(2*(R:ℝ))*F := by dsimp [θ]; field_simp
    rw [hexp]
    exact htr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hX.le) (Real.rpow_nonneg (zero_lt_one.trans hL).le _))
  have hexp : 2*Cβ=4*C := by rw [hCβ]; ring
  rw [hexp] at hpair henergy
  rw [mul_assoc 1040 (D:ℝ)] at hpair
  have hbound := normalized_pair_bound (C := C) hL.le hθ hθ1 hlog hX (by positivity)
    hDY hζ hK (by linarith : 1 ≤ K₂+15*K₄+1) hs he (norm_nonneg _) henergy ht hpair
  have hLp := zero_lt_one.trans hL
  have hd : 0 < (D:ℝ) := by positivity
  have hvsq := pow_le_pow_left₀ hV hVhi 2
  have hpow : 4*C-2*ζ-F = -E := by rw [hF]; ring
  rw [hpow,Real.rpow_neg hLp.le] at hbound
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg V) hd.le)]
  refine (mul_le_mul_of_nonneg_left hbound (div_nonneg (sq_nonneg V) hd.le)).trans ?_
  calc _ = V^2*(1040*Real.exp (9*(k:ℝ))*K*(K₂+15*K₄+1)*Real.exp (2*ζ*γ⁻¹))*
             ((M:ℝ)*B)*Y/L^E*s^(1-θ) := by dsimp only [X]; field_simp [hd.ne']
       _ ≤ _ := by gcongr

end GoldbachPowers113.Endpoint
