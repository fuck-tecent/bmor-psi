import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Bilinear.Twist
namespace KcShift95.Bilinear
open scoped BigOperators
open Finset Classical
noncomputable section

lemma perron_logs {L Z : ℝ} (hL : 98 ≤ L) (hZ : 4 ≤ Z) (hz : (Z+4)*Real.log L ≤ L) :
    let T := L^Z
    let ℓ := L+10
    4 ≤ T ∧ 0 < ℓ ∧ 2+Real.log (max 1 (T*ℓ)) ≤ (Z+4)*Real.log L ∧
      2+Real.log (max 1 (T*ℓ)) ≤ L := by
  dsimp only
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hT : L ≤ L^Z := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (1:ℝ)≤Z)
  have ht0 : 0 < L^Z := hL0.trans_le hT
  have hℓ0 : 0 < L+10 := by linarith
  have htℓ : 1 ≤ L^Z*(L+10) := by nlinarith
  have hℓ := Real.log_le_log hℓ0 (show L+10 ≤ 2*L by linarith)
  rw [Real.log_mul (by norm_num) hL0.ne'] at hℓ
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hlL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    linarith [Real.exp_one_lt_d9]
  have hq : 2+Real.log (max 1 (L^Z*(L+10))) ≤ (Z+4)*Real.log L := by
    rw [max_eq_right htℓ,Real.log_mul ht0.ne' hℓ0.ne',Real.log_rpow hL0]
    linarith
  exact ⟨by linarith,hℓ0,hq,hq.trans hz⟩

lemma perron_error_bound {A : Finset ℕ} {V X M L Z Λ C P K δ : ℝ}
    (hV : 0 ≤ V) (hX : 0 ≤ X) (hM : 0 ≤ M) (hL : 98 ≤ L) (hZ : 0 ≤ Z)
    (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ L)
    (hZP : C+P+2 ≤ Z/2)
    (h1 : V*(A.sum (fun a : ℕ => (1:ℝ)/(a:ℝ))) ≤ 1)
    (h2 : V*(A.card:ℝ) ≤ Real.exp K)
    (h3 : M*Real.exp (δ*L) ≤ X)
    (h4 : 6*L^(C+P+1)*Real.exp K ≤ Real.exp (δ*L)) :
    (V*L^C) * (A.sum (fun a : ℕ => X*(1/Real.sqrt (L^Z)+48*Λ*(1/Real.sqrt (L^Z)))/(a:ℝ) +
                                      M*(1/Real.sqrt (L^Z)+2*Λ))) ≤ X*L^(-P) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hs : Real.sqrt (L^Z) = L^(Z/2) := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL0.le]; congr 1; ring
  have hs1 : 1 ≤ L^(Z/2) := Real.one_le_rpow hL1 (by linarith)
  let K₁ := 1/Real.sqrt (L^Z)+48*Λ*(1/Real.sqrt (L^Z))
  let K₂ := 1/Real.sqrt (L^Z)+2*Λ
  have hK₁ : K₁ ≤ 49*L/L^(Z/2) := by
    unfold K₁
    rw [hs]
    have he : 1/L^(Z/2)+48*Λ*(1/L^(Z/2)) = (1+48*Λ)/L^(Z/2) := by ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hK₂ : K₂ ≤ 3*L := by
    unfold K₂
    rw [hs]
    have he : 1/L^(Z/2) ≤ 1 := (div_le_one (by positivity)).mpr hs1
    linarith
  have hK₁0 : 0 ≤ K₁ := by unfold K₁; positivity
  have hK₂0 : 0 ≤ K₂ := by unfold K₂; positivity
  have hsplit : (A.sum (fun a : ℕ => X*K₁/(a:ℝ)+M*K₂)) =
      X*K₁*(A.sum (fun a : ℕ => (1:ℝ)/(a:ℝ)))+(A.card:ℝ)*(M*K₂) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun a _ => by ring
  have hq1 : L^C*(X*K₁) ≤ X*L^(-P)/2 := by
    have he : L^C*(X*(49*L/L^(Z/2))) = 49*X*L^(C+1-Z/2) := by
      rw [Real.rpow_sub hL0,Real.rpow_add hL0,Real.rpow_one]
      ring
    have hp := Real.rpow_le_rpow_of_exponent_le hL1 (show C+1-Z/2 ≤ -P-1 by linarith)
    have hp' := mul_le_mul_of_nonneg_left hp (show 0 ≤ 49*X by positivity)
    calc L^C*(X*K₁) ≤ L^C*(X*(49*L/L^(Z/2))) := by gcongr
      _ = _ := he
      _ ≤ 49*X*L^(-P-1) := hp'
      _ = (X*L^(-P))*(49/L) := by rw [Real.rpow_sub hL0,Real.rpow_one]; ring
      _ ≤ (X*L^(-P))*(1/2) := by
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hL0).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  have hq2 : L^C*(Real.exp K*(M*K₂)) ≤ X*L^(-P)/2 := by
    have h := mul_le_mul_of_nonneg_right h4 (show 0 ≤ M*L^(-P)/2 by positivity)
    have ht := mul_le_mul_of_nonneg_right h3 (show 0 ≤ L^(-P)/2 by positivity)
    have hpow : L^(C+P+1)*L^(-P)=L^C*L := by
      rw [← Real.rpow_add hL0,show C+P+1 + -P = C+1 by ring,Real.rpow_add hL0,Real.rpow_one]
    calc L^C*(Real.exp K*(M*K₂)) ≤ L^C*(Real.exp K*(M*(3*L))) := by gcongr
      _ = (6*L^(C+P+1)*Real.exp K)*(M*L^(-P)/2) := by
        calc _ = 3*Real.exp K*M*(L^C*L) := by ring
          _ = _ := by rw [← hpow]; ring
      _ ≤ Real.exp (δ*L)*(M*L^(-P)/2) := h
      _ = (M*Real.exp (δ*L))*(L^(-P)/2) := by ring
      _ ≤ X*(L^(-P)/2) := ht
      _ = _ := by ring
  change (V*L^C)*(A.sum (fun a : ℕ => X*K₁/(a:ℝ)+M*K₂)) ≤ _
  rw [hsplit]
  calc _ = L^C*(X*K₁*(V*(A.sum (fun a : ℕ => (1:ℝ)/(a:ℝ)))))+
        L^C*((V*(A.card:ℝ))*(M*K₂)) := by ring
    _ ≤ L^C*(X*K₁*1)+L^C*(Real.exp K*(M*K₂)) := by gcongr
    _ ≤ _ := by rw [mul_one]; linarith

end
end KcShift95.Bilinear
