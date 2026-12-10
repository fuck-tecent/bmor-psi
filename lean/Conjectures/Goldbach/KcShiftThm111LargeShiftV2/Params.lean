import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs

namespace KcT111

open Filter Asymptotics

theorem params {D γ θ : ℝ} {k : ℕ} (hD : 0 ≤ D) (hγ : 0 < γ) (hθ0 : 0 < θ) (hθh : θ < 1 / 2)
    (hk : 6 + 4 * (D + γ) < (k : ℝ)) :
    ∃ θ₂ ζ ι ϱ C E t c : ℝ, KcShiftReg.ParamHypR θ θ₂ ζ ι ϱ C E t k ∧ 99 / 100 ≤ ζ ∧ 0 < c ∧
      5 / 2 - C - E / 2 = -(D + γ) - c := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = (k : ℝ) - 6 - 4 * (D + γ) := ⟨_, rfl⟩
  have hkpos : (0 : ℝ) < k := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hΔk : Δ < k := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Δ / k := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact div_pos hΔ0 hkpos
  have hq1 : q < 1 := by rw [hq, div_lt_one hkpos]; exact hΔk
  have hqk : q * k = Δ := by rw [hq]; field_simp
  obtain ⟨m, hm0, hm1, hm2⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 100 ∧ m ≤ Δ / 16 :=
    ⟨min (1 / 100) (Δ / 16), lt_min (by norm_num) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  have hιk : (1 - q / 4) * (k : ℝ) = k - Δ / 4 := by rw [← hqk]; ring
  have hk1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  refine ⟨q / 24, 1 - m, 1 - q / 4, 1 - q / 8, Δ / 32, 5 + 2 * (D + γ),
    (5 + 2 * (D + γ) + 4 * (Δ / 32) - 2 * (1 - m)) + Δ / 16, Δ / 32, ?_, by linarith,
    by linarith, by ring⟩
  unfold KcShiftReg.ParamHypR KcShiftReg.FparR
  refine ⟨hθ0, hθh, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hk1,
    by linarith, by linarith, by linarith⟩

theorem pc_fam_event {K θ₂ : ℝ} (hθ₂ : 0 < θ₂) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → 1 ≤ Real.log x ∧
      K * Real.log (Real.log x) ≤ Real.log x ^ θ₂ := by
  have h2 : (fun y => K * Real.log y) =o[atTop] (fun y => y ^ θ₂) :=
    (isLittleO_log_rpow_atTop hθ₂).const_mul_left K
  have h3 := h2.def one_pos
  have h4 := Real.tendsto_log_atTop.eventually h3
  have h5 := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h4.and h5)
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨ha, hb⟩ := hX x hx
  refine ⟨hb, ?_⟩
  have hL0 : 0 ≤ Real.log x := by linarith
  have hr : 0 ≤ Real.log x ^ θ₂ := Real.rpow_nonneg hL0 θ₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, one_mul] at ha
  exact le_trans (le_abs_self _) ha

theorem fam {k : ℕ} (hk : 1 ≤ k) {B₀ B θ₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB : B₀ ≤ B) (hθ₂ : 0 < θ₂) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → KcShiftP71.Fam71 x k (lam B x) B₀ θ₂ := by
  obtain ⟨X, hX⟩ := pc_fam_event (K := (7 : ℝ) ^ (k - 1) * B) hθ₂
  refine ⟨max 3 X, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨hL1, hLk⟩ := hX x (le_trans (le_max_right _ _) hx)
  have hLL : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hL1
  refine ⟨?_, ?_, ?_⟩
  · simp only [lam, Nat.sub_self, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right hB hLL
  · simp only [lam]
    exact hLk
  · intro i hi _
    have h7 : (7 : ℝ) ^ (i + 1 - 1) = 7 * 7 ^ (i - 1) := by
      rw [show i + 1 - 1 = i - 1 + 1 by omega, pow_succ]; ring
    simp only [lam]
    rw [h7]
    apply le_of_eq
    ring

end KcT111
