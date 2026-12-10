import Mathlib

namespace KcSieveInterior

open Filter
open scoped Topology

private theorem eventually_log_poly_le_rpow (a b γ : ℝ) (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, a + b * Real.log x ≤ x ^ γ := by
  have hlog := (isLittleO_log_rpow_atTop hγ).tendsto_div_nhds_zero
  have hinv : Tendsto (fun x : ℝ => 1 / x ^ γ) atTop (𝓝 0) := by
    simpa only [one_div, Real.rpow_neg] using
      ((tendsto_rpow_neg_atTop hγ).congr' ((eventually_ge_atTop (0 : ℝ)).mono
        (fun x hx => Real.rpow_neg hx γ)))
  have hsum : Tendsto (fun x : ℝ => (a + b * Real.log x) / x ^ γ) atTop (𝓝 0) := by
    simpa only [add_div, div_eq_mul_inv, add_mul, mul_assoc, mul_zero, add_zero, one_mul] using (hinv.const_mul a).add (hlog.const_mul b)
  filter_upwards [hsum.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (0 : ℝ)] with x hx hx0
  exact (div_le_one (Real.rpow_pos_of_pos hx0 γ)).mp hx

/-- The height is a fixed power of `log N`. Its integral costs at most an
arbitrarily small logarithmic power, with arbitrary savings in the remaining
error before the bounded coefficient multiplier. -/
theorem eventually_perron_budget {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 < γ) :
    ∃ P : ℝ, 0 < P ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N : ℝ)
      let Δ := Nat.ceil ((N : ℝ) / L ^ P)
      let T := L ^ (2 * P)
      1 ≤ N ∧ 1 ≤ Δ ∧ 1 ≤ T ∧ T ≤ (N : ℝ) ∧ ∀ (u v M R : ℕ),
        (N : ℝ) / 4 ≤ (u : ℝ) → u ≤ v → v ≤ N → M * R ≤ N →
        let K₀ := Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2
        K₀ ≤ L ^ γ ∧
          (K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) +
              (N : ℝ) * (16 * (N : ℝ) / (T * (Δ : ℝ))) ≤ 36 * (N : ℝ) * L ^ (-A) := by
  let P := A + γ + 1
  have hP : 0 < P := by dsimp [P]; linarith
  refine ⟨P, hP, ?_⟩
  have hlogTrend : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow := hlogTrend.eventually (eventually_ge_atTop (1 : ℝ))
  have hlogs := hlogTrend.eventually (eventually_log_poly_le_rpow (Real.log 16 + 2) (4 * P) γ hγ)
  have hlo := (isLittleO_log_rpow_rpow_atTop P (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hNcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpowN := hNcast.eventually hlo
  filter_upwards [eventually_ge_atTop (4 : ℕ), hlow, hlogs, hpowN] with N hN hL hlogs hpowN
  let L := Real.log (N : ℝ)
  let X := (N : ℝ) / L ^ P
  let Δ := Nat.ceil X
  let T := L ^ (2 * P)
  change 1 ≤ N ∧ 1 ≤ Δ ∧ 1 ≤ T ∧ T ≤ (N : ℝ) ∧ _
  have hL0 : 0 < L := by change 1 ≤ L at hL; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast show 0 < N by omega
  have hLP : 0 < L ^ P := Real.rpow_pos_of_pos hL0 _
  have hLγ : (1 : ℝ) ≤ L ^ γ := Real.one_le_rpow hL hγ.le
  have hT : 1 ≤ T := Real.one_le_rpow hL (by positivity)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hsqrt : L ^ P ≤ Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    change ‖L ^ P‖ ≤ 1 * ‖(N : ℝ) ^ (1 / 2 : ℝ)‖ at hpowN
    simpa only [one_mul, Real.norm_of_nonneg hLP.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hN0.le (1 / 2 : ℝ))] using hpowN
  have hTdef : T = L ^ P * L ^ P := by
    rw [← Real.rpow_add hL0]
    simp only [T, two_mul]
  have hTN : T ≤ (N : ℝ) := by
    rw [hTdef]
    exact (mul_le_mul hsqrt hsqrt hLP.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hN0.le)
  have hsqrtX : Real.sqrt (N : ℝ) ≤ X := by
    apply (le_div_iff₀ hLP).2
    calc
      Real.sqrt (N : ℝ) * L ^ P ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = (N : ℝ) := Real.mul_self_sqrt hN0.le
  have hX1 : (1 : ℝ) ≤ X := (Real.one_le_sqrt.mpr (by exact_mod_cast show 1 ≤ N by omega)).trans hsqrtX
  have hXΔ : X ≤ (Δ : ℝ) := Nat.le_ceil _
  have hΔ1 : 1 ≤ Δ := by exact_mod_cast hX1.trans hXΔ
  have hΔ2 : (Δ : ℝ) ≤ 2 * X := by
    have h := Nat.ceil_lt_add_one (zero_le_one.trans hX1)
    dsimp [Δ]
    linarith
  refine ⟨by omega, hΔ1, hT, hTN, fun u v M R hu huv hv hMR => ?_⟩
  let α := (u : ℝ) - 1 / 2
  let β := ((v + 1 : ℕ) : ℝ) - 1 / 2
  let K₀ := Real.log (β / α) + 2 * Real.log T + 2
  change K₀ ≤ L ^ γ ∧ _
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hαl : (N : ℝ) / 8 ≤ α := by dsimp [α]; linarith
  have hα : 0 < α := (by positivity : 0 < (N : ℝ) / 8).trans_le hαl
  have hαβ : α ≤ β := by
    have h := (show (u : ℝ) ≤ (v : ℝ) by exact_mod_cast huv)
    dsimp [α, β]; push_cast; linarith
  have hβu : β ≤ 2 * (N : ℝ) := by
    have h := (show (v : ℝ) ≤ (N : ℝ) by exact_mod_cast hv)
    dsimp [β]; push_cast; linarith
  have hratio : β / α ≤ 16 := by
    apply (div_le_iff₀ hα).2
    linarith
  have hK : K₀ ≤ L ^ γ := by
    have hψ := Real.log_le_log (div_pos (hα.trans_le hαβ) hα) hratio
    dsimp [K₀]
    rw [show Real.log T = (2 * P) * Real.log L from Real.log_rpow hL0 (2 * P)]
    change Real.log 16 + 2 + 4 * P * Real.log L ≤ L ^ γ at hlogs
    linarith
  have hK0 : 0 ≤ K₀ := by
    dsimp [K₀]
    linarith [Real.log_nonneg ((one_le_div hα).2 hαβ), Real.log_nonneg hT]
  have hmin : ((min M R : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hprod : min M R * min M R ≤ N :=
      (Nat.mul_le_mul (min_le_left M R) (min_le_right M R)).trans hMR
    have hreal : ((min M R : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by rw [pow_two]; exact_mod_cast hprod
    exact (Real.le_sqrt (Nat.cast_nonneg _) hN0.le).mpr hreal
  have hnear : (K₀ + 1) * (4 * (Δ : ℝ) + 2 * (min M R : ℕ)) ≤ 20 * (N : ℝ) * L ^ (-A) := by
    have hspan : 4 * (Δ : ℝ) + 2 * (min M R : ℕ) ≤ 10 * X := by
      linarith only [hΔ2, hmin.trans hsqrtX]
    have hfac : K₀ + 1 ≤ 2 * L ^ γ := by linarith
    have hidentity : L ^ γ / L ^ P = L ^ (γ - P) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hL0.le, ← Real.rpow_add hL0]; rfl
    calc
      _ ≤ (2 * L ^ γ) * (10 * X) := mul_le_mul hfac hspan (by positivity) (by positivity)
      _ = 20 * (N : ℝ) * L ^ (γ - P) := by
        rw [← hidentity]; simp only [X, div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [P]; linarith)) (by positivity)
  have hTΔ : (N : ℝ) * L ^ P ≤ T * (Δ : ℝ) := by
    calc
      (N : ℝ) * L ^ P = T * X := by rw [hTdef]; dsimp [X]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hXΔ hT0.le
  have hfar : (N : ℝ) * (16 * (N : ℝ) / (T * (Δ : ℝ))) ≤ 16 * (N : ℝ) * L ^ (-A) := by
    calc
      _ ≤ (N : ℝ) * (16 * (N : ℝ) / ((N : ℝ) * L ^ P)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hTΔ) hN0.le
      _ = 16 * (N : ℝ) * L ^ (-P) := by rw [Real.rpow_neg hL0.le]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL (by dsimp [P]; linarith)) (by positivity)
  constructor
  · exact hK
  · linarith only [hnear, hfar]

end KcSieveInterior
