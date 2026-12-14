import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.ThinSample

open Finset Filter
noncomputable section

namespace Slim

theorem from_matching (hm : ∃ δ : ℝ, 0 < δ ∧ ∀ α : ℝ, 0 < α →
    ∃ (H : ℕ) (b : ℝ), 5 ≤ H ∧ 0 < b ∧ ∀ᶠ N : ℝ in Filter.atTop,
      ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c → c ≤ 1 →
      ∃ P : Finset (ℕ × ℕ), Matching N c α H P ∧ b * (c*N) ≤ (P.card : ℝ)) : (by
  classical
  exact ∃ δ : ℝ, 0 < δ ∧
    ∀ (α ε : ℝ), 0 < α → 0 < ε →
      ∃ b x₀ : ℝ, 0 < b ∧ 2 ≤ x₀ ∧
        ∀ (x c : ℝ), x₀ ≤ x → (Real.log x) ^ (-δ) ≤ c → c ≤ 1 →
          b * c * Real.sqrt x / (Real.log x) ^ (Real.log 2 + ε) ≤
            (((Finset.Icc (⌊x⌋₊ + 1) (⌊x + c * Real.sqrt x⌋₊)).filter
              (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊x ^ α⌋₊ + 1))).card : ℝ)) := by
  obtain ⟨δ,hδ,h⟩ := hm
  refine ⟨δ,hδ,?_⟩
  intro α ε hα hε
  obtain ⟨H,b,hH,hb,hP⟩ := h α hα
  obtain ⟨K,hK,hQ⟩ := good_matching α b δ ε H hb hε hH
  have hk : 0 < K := by linarith
  have he : ∀ᶠ N : ℝ in atTop, ∀ c : ℝ, (Real.log (N^2)) ^ (-δ) ≤ c → c ≤ 1 →
      b/(4*K^2) * c * N / (Real.log (N^2)) ^ (Real.log 2 + ε) ≤ (hits N c α).card := by
    filter_upwards [hP,hQ,eventually_ge_atTop (3:ℝ)] with N hp hq hN
    intro c hc hc1
    have hlog : 0 < Real.log (N^2) := Real.log_pos (by nlinarith only [hN])
    have hcp := lt_of_lt_of_le (Real.rpow_pos_of_pos hlog _) hc
    obtain ⟨P,hp₁,hp₂⟩ := hp c hc hc1
    obtain ⟨Q,hq₁,hq₂,hq₃⟩ := hq c hc hc1 P hp₁ hp₂
    have hu := hq₂.trans (product_count N c α K _ H P Q hN hcp hH hk.le
      (Real.rpow_nonneg hlog.le _) hp₁ hq₁ hq₃)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hlog _), div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hu]
  obtain ⟨X,hX⟩ := eventually_atTop.1 (Real.tendsto_sqrt_atTop.eventually he)
  refine ⟨b/(4*K^2),max 2 X,by positivity,le_max_left _ _,?_⟩
  intro x c hx hc hc1
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 2).trans ((le_max_left _ _).trans hx)
  have hr := hX x ((le_max_right _ _).trans hx) c
  unfold hits at hr
  rw [Real.sq_sqrt hx₀] at hr
  exact hr hc hc1

end Slim
