import Mathlib
namespace KcShift95.Reduction
open Finset
noncomputable section

lemma error_power (L E d u : ℝ) (hL : 1 ≤ L) (hud : L^(-d) ≤ u) :
    L^(-(E+d+1)) * L ≤ L^(-E)*u := by
  have h0 : 0 < L := by linarith
  calc L^(-(E+d+1))*L = L^(-(E+d+1))*L^(1:ℝ) := by rw [Real.rpow_one]
       _ = L^(-E)*L^(-d) := by
         rw [← Real.rpow_add h0, ← Real.rpow_add h0]
         congr 1
         ring
       _ ≤ _ := mul_le_mul_of_nonneg_left hud (by positivity)

lemma err_small (L E d u : ℝ) (hL : 1 ≤ L) (hud : L^(-d) ≤ u) :
    L^(-(E+d+1)) ≤ L^(-E)*u :=
  (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) hL).trans (error_power L E d u hL hud)

lemma pos_norm_scale (x : ℝ) (z : ℂ) (hx : 0 ≤ x) :
    ‖(x:ℂ)*z‖ = x*‖z‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]

/-- Separate the genuine localized spectral bound from the summable per-scale row errors. -/
theorem minor_scale_sum {I : Finset ℕ} {a b : ℕ → ℂ} {s : ℕ → ℝ}
    {L E d u W Cb Cs Csd : ℝ} (hL : 1 ≤ L) (hud : L^(-d) ≤ u)
    (hW : 0 ≤ W) (hCb : 0 ≤ Cb) (hCs : 0 ≤ Cs) (hI : (I.card : ℝ) ≤ L)
    (hbad : ∀ r ∈ I, ‖a r-b r‖ ≤ Cb*W*L^(-(E+d+1)))
    (hspec : ∀ r ∈ I, ‖b r‖ ≤ Cs*W*(L^(-E)*u)*s r)
    (hsd : ∑ r ∈ I,s r ≤ Csd) :
    ‖∑ r ∈ I,a r‖ ≤ (Cb+Cs*Csd)*W*(L^(-E)*u) := by
  have hU : 0 ≤ L^(-E)*u := mul_nonneg (Real.rpow_nonneg (by linarith) _) ((Real.rpow_nonneg (by linarith) _).trans hud)
  have hstep : ∀ r ∈ I, ‖a r‖ ≤ Cb*W*L^(-(E+d+1)) + Cs*W*(L^(-E)*u)*s r := by
    intro r hr
    calc ‖a r‖ = ‖(a r-b r)+b r‖ := by rw [sub_add_cancel]
      _ ≤ ‖a r-b r‖+‖b r‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hbad r hr) (hspec r hr)
  have hb : (I.card:ℝ)*(Cb*W*L^(-(E+d+1))) ≤ Cb*W*(L^(-E)*u) := by
    calc (I.card:ℝ)*(Cb*W*L^(-(E+d+1))) ≤ L*(Cb*W*L^(-(E+d+1))) :=
        mul_le_mul_of_nonneg_right hI (by positivity)
      _ = Cb*W*(L^(-(E+d+1))*L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (error_power L E d u hL hud) (mul_nonneg hCb hW)
  have hs := mul_le_mul_of_nonneg_left hsd (mul_nonneg (mul_nonneg hCs hW) hU)
  calc ‖∑ r ∈ I,a r‖ ≤ ∑ r ∈ I, ‖a r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ I,(Cb*W*L^(-(E+d+1))+Cs*W*(L^(-E)*u)*s r) := sum_le_sum hstep
    _ = (I.card:ℝ)*(Cb*W*L^(-(E+d+1)))+Cs*W*(L^(-E)*u)*(∑ r ∈ I,s r) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    _ ≤ _ := (add_le_add hb hs).trans_eq (by ring)

theorem square_join {Q : ℝ} {Maj Prim Dy : ℂ} {M L E d u C₁ C₂ C₃ C₄ : ℝ}
    (hQ : 0 ≤ Q) (hM : 0 ≤ M) (hL : 1 ≤ L) (hud : L^(-d) ≤ u)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (h₁ : ‖(Q:ℂ)-Maj-Prim‖ ≤ C₁*M*L^(-(E+d+1)))
    (h₂ : ‖Prim-Dy‖ ≤ C₂*M*L^(-(E+d+1)))
    (h₃ : ‖Maj‖ ≤ C₃*M*L^(-(E+d+1)))
    (h₄ : ‖Dy‖ ≤ C₄*M*(L^(-E)*u)) : Q ≤ (C₁+C₂+C₃+C₄)*M*(L^(-E)*u) := by
  have he := err_small L E d u hL hud
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC₁ hM))
  have h₂' := h₂.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC₂ hM))
  have h₃' := h₃.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hC₃ hM))
  have hid : (Q:ℂ) = ((Q:ℂ)-Maj-Prim)+(Prim-Dy)+Maj+Dy := by ring
  calc Q = ‖(Q:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hQ]
    _ ≤ ‖(Q:ℂ)-Maj-Prim‖+‖Prim-Dy‖+‖Maj‖+‖Dy‖ := by
      conv_lhs => rw [hid]
      apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      apply (norm_add_le _ _).trans
      apply add_le_add _ le_rfl
      exact norm_add_le _ _
    _ ≤ _ := (add_le_add (add_le_add (add_le_add h₁' h₂') h₃') h₄).trans_eq (by ring)
end
end KcShift95.Reduction
