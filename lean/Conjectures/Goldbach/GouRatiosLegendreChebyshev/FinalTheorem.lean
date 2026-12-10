import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalMain

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

theorem ft_pow_two_fifths {H₀ : ℝ} {n : ℕ} (hH₀ : 0 ≤ H₀)
    (hn : H₀ ^ (5 / 2 : ℝ) ≤ (n : ℝ)) : H₀ ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
  have h1 : (H₀ ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hH₀ _) hn (by norm_num)
  rw [← Real.rpow_mul hH₀] at h1
  norm_num at h1
  exact h1

theorem ft_cond_upper {N Θ : ℝ} (hN : 16 ≤ N) (hΘ0 : 0 < Θ) (hΘN : Θ ≤ N) :
    N ^ 2 / 2 ≤ N ^ 2 - Θ ∧ 1 ≤ N ^ 2 - Θ ∧ N ^ 2 - Θ ≤ N ^ 2 + (2 * N + 1) ∧
      N ^ 2 + (2 * N + 1) - (N ^ 2 - Θ) ≤ 4 * N ∧ N ^ 2 + (2 * N + 1) + Θ ≤ 2 * N ^ 2 := by
  have hN2 : 16 * N ≤ N ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem ft_cond_lower {N Θ : ℝ} (hN : 16 ≤ N) (hΘ0 : 0 < Θ) (hΘN : Θ ≤ N) :
    N ^ 2 / 2 ≤ N ^ 2 ∧ 1 ≤ N ^ 2 ∧ N ^ 2 ≤ N ^ 2 + (2 * N + 1) - Θ ∧
      N ^ 2 + (2 * N + 1) - Θ - N ^ 2 ≤ 4 * N ∧ N ^ 2 + (2 * N + 1) - Θ + Θ ≤ 2 * N ^ 2 := by
  have hN2 : 16 * N ≤ N ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem ft_final {S N Θ K γ P U L : ℝ} (hΘ0 : 0 < Θ) (hK0 : 0 ≤ K) (hγ0 : 0 ≤ γ)
    (hlow : L / Θ ≤ S) (hupp : S ≤ U / Θ)
    (hU : U - Θ * (N ^ 2 + (2 * N + 1) - (N ^ 2 - Θ)) ≤ Θ * K * γ)
    (hL : -(Θ * K * γ) ≤ L - Θ * (N ^ 2 + (2 * N + 1) - Θ - N ^ 2))
    (hΘle : Θ ≤ P) (hγle : γ ≤ P) :
    |S - (2 * N + 1)| ≤ (1 + K) * P := by
  have hUdiv : U / Θ ≤ (2 * N + 1) + Θ + K * γ := by
    rw [div_le_iff₀ hΘ0]
    have h2 : Θ * (N ^ 2 + (2 * N + 1) - (N ^ 2 - Θ)) = Θ * ((2 * N + 1) + Θ) := by ring
    rw [h2] at hU
    have h3 : ((2 * N + 1) + Θ + K * γ) * Θ = Θ * ((2 * N + 1) + Θ) + Θ * K * γ := by ring
    rw [h3]
    linarith
  have hLdiv : (2 * N + 1) - Θ - K * γ ≤ L / Θ := by
    rw [le_div_iff₀ hΘ0]
    have h2 : Θ * (N ^ 2 + (2 * N + 1) - Θ - N ^ 2) = Θ * ((2 * N + 1) - Θ) := by ring
    rw [h2] at hL
    have h3 : ((2 * N + 1) - Θ - K * γ) * Θ = Θ * ((2 * N + 1) - Θ) - Θ * K * γ := by ring
    rw [h3]
    linarith
  have hKγ : K * γ ≤ K * P := mul_le_mul_of_nonneg_left hγle hK0
  have hsum : Θ + K * γ ≤ (1 + K) * P := by
    have : (1 + K) * P = P + K * P := by ring
    rw [this]
    linarith
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- The consecutive-squares Chebyshev asymptotic from the ratios hypothesis and RH. -/
theorem legendre_from_RC {ω : ℝ} (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hRC : RC ω)
    (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      |(∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ)) -
        (2 * (n : ℝ) + 1)| ≤ C * (n : ℝ) ^ (1 - ω / 3 + ε) := by
  set e : ℝ := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  obtain ⟨CB, H₀, hCB, hH₀, hblock⟩ := block_bound hω hω2 hRC hRH (η := e / 100) (ε := e / 4)
    (by positivity) (by linarith) (by positivity)
  have hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4) := hblock
  obtain ⟨CF, hCF, hF⟩ := Zl_line_bound hRH hd hd1 (ε := e / 8) (by positivity)
  have hF' : ∀ t : ℝ, ‖Zl (((1 / 2 + e / 100 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      CF * (1 + |t|) ^ (e / 8) := hF
  refine ⟨1 + (80 + 2 * (48 * CF + 16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) +
    64 * CF)), by positivity, max 16 ⌈H₀ ^ (5 / 2 : ℝ)⌉₊, ?_⟩
  intro n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hnH' : H₀ ^ (5 / 2 : ℝ) ≤ (n : ℝ) := by
    have h1 : ⌈H₀ ^ (5 / 2 : ℝ)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hnH : H₀ ≤ (n : ℝ) ^ (2 / 5 : ℝ) := ft_pow_two_fifths (by linarith) hnH'
  have hN16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hΘ0 : 0 < (n : ℝ) ^ (1 - ω / 3) := Real.rpow_pos_of_pos hN0 _
  have hΘN : (n : ℝ) ^ (1 - ω / 3) ≤ (n : ℝ) := fs_Theta_le hN1 hω
  obtain ⟨hlow, hupp⟩ := psi_sandwich (n := n) (Θ := (n : ℝ) ^ (1 - ω / 3)) (by omega) hΘ0 hΘN
  obtain ⟨u1, u2, u3, u4, u5⟩ := ft_cond_upper hN16 hΘ0 hΘN
  obtain ⟨l1, l2, l3, l4, l5⟩ := ft_cond_lower hN16 hΘ0 hΘN
  have hU := fs_config hRH he0 he1 hω hω2 hCB.le hB hF' hn16 hnH u1 u2 u3 u4 u5
  have hL := fs_config hRH he0 he1 hω hω2 hCB.le hB hF' hn16 hnH l1 l2 l3 l4 l5
  have hΘle : (n : ℝ) ^ (1 - ω / 3) ≤ (n : ℝ) ^ (1 - ω / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hγle : (n : ℝ) ^ (1 - ω / 3 + e / 2) ≤ (n : ℝ) ^ (1 - ω / 3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact ft_final hΘ0 (by positivity) (Real.rpow_nonneg hN0.le _) hlow hupp (abs_le.mp hU).2
    (abs_le.mp hL).1 hΘle hγle

end

end GouLegendre
