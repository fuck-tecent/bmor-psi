import Mathlib
import Conjectures.Goldbach.KcTargetCor28Bilinear
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs

/-!
The verified bilinear corollary, specialised to the family of ranges of the frozen
statement and written in the conventions of `KC.Defs`.
-/

namespace KcThm12

open Filter

/-- `B * log (log N) ≤ (log N) ^ s` for large `N`, when `s > 0`. -/
theorem eventually_loglog_le (B s : ℝ) (hs : 0 < s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      B * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) ^ s := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ s) atTop (nhds 0) := by
    have := (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
    simpa using this
  have h2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ^ s)
      atTop (nhds 0) := h1.comp h2
  have h4 : ∀ᶠ N : ℕ in atTop,
      |Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) ^ s| < 1 / (|B| + 1) := by
    have hpos : (0 : ℝ) < 1 / (|B| + 1) := by positivity
    exact (Metric.tendsto_nhds.mp h3 _ hpos).mono (fun N hN => by
      rw [Real.dist_eq, sub_zero] at hN; exact hN)
  have h5 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (eventually_gt_atTop 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h4.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hlt, hL⟩ := hN₀ N hN
  have hLpos : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos (by linarith) s
  have hB1 : (0 : ℝ) < |B| + 1 := by positivity
  rw [abs_div, abs_of_pos hLpos, div_lt_iff₀ hLpos] at hlt
  have h6 : |Real.log (Real.log (N : ℝ))| * (|B| + 1) < Real.log (N : ℝ) ^ s := by
    have := mul_lt_mul_of_pos_right hlt hB1
    calc |Real.log (Real.log (N : ℝ))| * (|B| + 1)
        < 1 / (|B| + 1) * Real.log (N : ℝ) ^ s * (|B| + 1) := this
      _ = Real.log (N : ℝ) ^ s := by field_simp
  calc B * Real.log (Real.log (N : ℝ)) ≤ |B * Real.log (Real.log (N : ℝ))| := le_abs_self _
    _ = |B| * |Real.log (Real.log (N : ℝ))| := abs_mul _ _
    _ ≤ (|B| + 1) * |Real.log (Real.log (N : ℝ))| := by
        apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ = |Real.log (Real.log (N : ℝ))| * (|B| + 1) := by ring
    _ ≤ Real.log (N : ℝ) ^ s := h6.le

/-- `K * (log N) ^ s ≤ (log N) ^ t` for large `N`, when `s < t`. -/
theorem eventually_const_rpow_le (K s t : ℝ) (hst : s < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ t := by
  have h2 : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => x ^ (t - s)) atTop atTop := tendsto_rpow_atTop (by linarith)
  have h3 : ∀ᶠ N : ℕ in atTop, K ≤ Real.log (N : ℝ) ^ (t - s) :=
    (h1.comp h2).eventually (eventually_ge_atTop K)
  have h5 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    h2.eventually (eventually_gt_atTop 1)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h3.and h5)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hK, hL⟩ := hN₀ N hN
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hs : 0 < Real.log (N : ℝ) ^ s := Real.rpow_pos_of_pos hL0 s
  calc K * Real.log (N : ℝ) ^ s ≤ Real.log (N : ℝ) ^ (t - s) * Real.log (N : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right hK hs.le
    _ = Real.log (N : ℝ) ^ t := by
        rw [← Real.rpow_add hL0]; congr 1; ring

theorem lam_one (ε : ℝ) (N : ℕ) : lam ε N 1 = Real.log (N : ℝ) ^ (ε / 2) := by
  simp [lam]

theorem lam_succ (ε : ℝ) (N i : ℕ) (hi : 1 ≤ i) : 7 * lam ε N i = lam ε N (i + 1) := by
  unfold lam
  have h1 : ((i + 1 - 1 : ℕ) : ℝ) = ((i - 1 : ℕ) : ℝ) + 1 := by
    have : i + 1 - 1 = (i - 1) + 1 := by omega
    rw [this]; push_cast; ring
  rw [h1, Real.rpow_add (by norm_num : (0 : ℝ) < 7), Real.rpow_one]
  ring

/-- The bilinear corollary for the family of the frozen statement. -/
theorem typeII_apply (hZ : ZeroFree) (ε : ℝ) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ M₁ M₂ : ℕ, (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (M₁ : ℝ) → (N : ℝ) ^ ((1 : ℝ) / 20) ≤ (M₂ : ℝ) →
        ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
        ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ (2 : ℝ)) →
          (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0) →
        ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
          ‖∑ m ∈ Finset.Ioc a b,
              (if m = 1 ∨ zz N < (m.minFac : ℝ) then
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
              (if Nat.Coprime m N then (1 : ℂ) else 0) *
              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter
                  (fun n => Nat.Coprime n N ∧ u0 η N ≤ m * n ∧ m * n ≤ v0 η N),
                β n * Gf ε N k c (N - m * n)‖ ≤
            C₀ * (N : ℝ) * Real.log (N : ℝ) ^ (-(20 : ℝ)) := by
  obtain ⟨k₀, hk₀, hk⟩ := Conjectures.Goldbach.KcTargetCor28Bilinear hZ
    (ε / 4 + 1 / 8) ((3 : ℝ) / 8) (1 / 8) (1 / 2)
    (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by linarith)
    (by linarith) 2 20 (by norm_num) (by norm_num)
  refine ⟨k₀, hk₀, fun k hkk η hη hη4 => ?_⟩
  obtain ⟨B₀, hB₀, hB⟩ := hk k hkk
  obtain ⟨C₀, hC₀, N₀, hN₀⟩ := hB ((1 : ℝ) / 20) η (by norm_num) (by norm_num) hη (by linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_loglog_le B₀ (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_const_rpow_le ((7 : ℝ) ^ (((k - 1 : ℕ) : ℝ))) (ε / 2)
    (ε / 4 + 1 / 8) (by linarith)
  refine ⟨C₀, hC₀, max N₀ (max N₁ N₂), fun N hN M₁ M₂ hM₁ hM₂ a b ha hb β hβ hβ0 c hc => ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have h1 : B₀ * Real.log (Real.log (N : ℝ)) ≤ lam ε N 1 := by
    rw [lam_one]; exact hN₁ N hNN₁
  have h2 : lam ε N k ≤ Real.log (N : ℝ) ^ (ε / 4 + 1 / 8) := hN₂ N hNN₂
  have h3 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam ε N i ≤ lam ε N (i + 1) :=
    fun i hi _ => (lam_succ ε N i hi).le
  have hu : η * (N : ℝ) ≤ ((u0 η N : ℕ) : ℝ) := Nat.le_ceil _
  have hv : ((v0 η N : ℕ) : ℝ) ≤ (1 - η) * (N : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg N))
  have h := hN₀ N hNN₀ (lam ε N) h1 h2 h3 M₁ M₂ hM₁ hM₂ a b ha hb (u0 η N) (v0 η N) hu hv
    β hβ hβ0 c hc
  exact h

end KcThm12
