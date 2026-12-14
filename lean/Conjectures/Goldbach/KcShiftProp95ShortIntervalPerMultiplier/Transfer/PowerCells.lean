import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Transfer.Size
namespace KcShift95.Transfer
open ChowlaMT Classical
theorem cell_count_power (N : ℤ) (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ H₀ : ℕ, ∀ P : PrmW, HypW P → P.N = N → P.δ = δ → H₀ ≤ P.H →
      ∀ γ ∈ Gam P, (Sg γ : ℝ) ≤ (P.H : ℝ) ^ c₀ →
      ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ, 1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 2 →
        0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 →
        |(((Xg P γ).filter
            (fun t => phi P t ∈ Set.Icc a₁ a₂ ×ˢ (Set.Icc b₁ b₂ ×ˢ Set.Icc c₁ c₂))).card : ℝ) /
            (Areal P * (P.N₀ : ℝ)) -
          (6 / Real.pi ^ 2 * ChowlaMT.rho γ) * ((a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁))| ≤
          C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-c₀) := by
  obtain ⟨C, hC, h⟩ := cell_count_bound
  set C₀ : ℝ := C * ((N.natAbs.divisors.card : ℝ) + 1) ^ 3 with hC₀
  refine ⟨δ / 128, C₀, by positivity, by dsimp [C₀]; positivity, 4, ?_⟩
  intro P hP hPN hPδ hH γ hγ hS a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  obtain ⟨hA, hN, hAH, _, _⟩ := G11_pos P hP
  have hNN := hP.hN
  rw [hPδ] at hAH hNN
  have hmin : (P.H : ℝ) ^ δ ≤ min (Areal P) (P.N₀ : ℝ) := le_min hAH hNN
  have hH1 : (1 : ℝ) ≤ P.H := by exact_mod_cast (by omega : 1 ≤ P.H)
  have hH0 : (0 : ℝ) < P.H := lt_of_lt_of_le zero_lt_one hH1
  have hmin0 : 0 < min (Areal P) (P.N₀ : ℝ) := lt_min hA hN
  have hSmin : (Sg γ : ℝ) ≤ min (Areal P) (P.N₀ : ℝ) ^ (1 / 64 : ℝ) := by
    calc (Sg γ : ℝ) ≤ (P.H : ℝ) ^ (δ / 128) := hS
      _ ≤ (P.H : ℝ) ^ (δ * (1 / 64)) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      _ = ((P.H : ℝ) ^ δ) ^ (1 / 64 : ℝ) := Real.rpow_mul hH0.le _ _
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hH0.le _) hmin (by norm_num)
  have hpow : min (Areal P) (P.N₀ : ℝ) ^ (-1 / 8 : ℝ) ≤ (P.H : ℝ) ^ (-(δ / 128)) := by
    calc _ ≤ ((P.H : ℝ) ^ δ) ^ (-1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH0 _) hmin (by norm_num)
      _ = (P.H : ℝ) ^ (δ * (-1 / 8)) := (Real.rpow_mul hH0.le _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have key := h P hP γ hγ hSmin a₁ a₂ b₁ b₂ c₁ c₂ ha₁ ha₁₂ ha₂ hb₁ hb₁₂ hb₂ hc₁ hc₁₂ hc₂
  have hS1 : (1 : ℝ) ≤ Sg γ := by exact_mod_cast (Sg_props γ P.N.natAbs (G11_cop P hP hγ)).1
  have hSpow : (Sg γ : ℝ) ^ 4 ≤ (Sg γ : ℝ) ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  rw [hPN] at key
  refine key.trans ?_
  calc C * (Sg γ : ℝ) ^ 4 * (N.natAbs.divisors.card : ℝ) ^ 3 *
      min (Areal P) (P.N₀ : ℝ) ^ (-1 / 8 : ℝ)
      ≤ C * (Sg γ : ℝ) ^ 5 * ((N.natAbs.divisors.card : ℝ) + 1) ^ 3 *
        (P.H : ℝ) ^ (-(δ / 128)) := by gcongr <;> linarith
    _ = C₀ * (Sg γ : ℝ) ^ 5 * (P.H : ℝ) ^ (-(δ / 128)) := by rw [hC₀]; ring

end KcShift95.Transfer
