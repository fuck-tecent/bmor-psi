import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RawDrop
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeCount
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.PrimeLifts

/- Passage from the original energy to one nondegenerate, normalized average.
   The two W parameters are independent and the subdivision scale D is fixed
   before the limiting variable m. -/
namespace GBDiag

open Finset GreenTao Filter
open scoped BigOperators

namespace Refine

private theorem scales {w m : ℕ} (hm : 1 ≤ m) (hw : gtW w ≤ m) :
    0 < H w m ∧ m ≤ Y w m ∧ 2 * H w m ≤ R m * Y w m := by
  have hR : 0 < R m := by unfold R; positivity
  have h₁ : m ≤ H w m / R m := by
    rw [Nat.le_div_iff_mul_le hR, H, Nat.le_div_iff_mul_le (show 0 < gtW w from TZPS.primorial_pos w)]
    calc
      _ ≤ m * R m * m := Nat.mul_le_mul_left _ hw
      _ = X m := by unfold R X; ring
      _ ≤ _ := by omega
  have h₂ := (Nat.div_lt_iff_lt_mul hR).mp (Nat.lt_succ_self (H w m / R m))
  have h₃ := (Nat.le_div_iff_mul_le hR).mp h₁
  exact ⟨lt_of_lt_of_le (by positivity) h₃, by unfold Y; omega,
    by unfold Y; nlinarith⟩

private theorem level_small {m : ℕ} (hm : 1 ≤ m) :
    (level m:ℝ)^3 ≤ Real.sqrt (m:ℝ) := by
  have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  unfold level gtR
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3) ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _), Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hmr (by norm_num [gtExpo])

private theorem cost_small {D : ℕ} (hD : 0 < D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℕ, m ≤ M →
      (18*(3*10^10)) * (4 * D * ((100 * Real.log (m:ℝ))^4 * (level m:ℝ)^3) / (M:ℝ)) ≤ ε := by
  let K : ℝ := 18*(3*10^10)*4*D*100^4
  have hk : 0 < K := by unfold K; positivity
  have hlim := (isLittleO_log_rpow_rpow_atTop (↑(4:ℕ)) (by norm_num : (0:ℝ) < 1/2)).def
    (div_pos he hk)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,
    eventually_ge_atTop (1:ℕ)] with m h hm M hM
  simp only [Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ Real.log (m:ℝ)^4)] at h
  have hm' : (m:ℝ) ≤ M := by exact_mod_cast hM
  have hm'' : 0 < (M:ℝ) := by exact_mod_cast hm.trans hM
  calc
    _ = K * (Real.log (m:ℝ))^4 * (level m:ℝ)^3 / (M:ℝ) := by unfold K; ring
    _ ≤ K * (ε / K * Real.sqrt (m:ℝ)) * Real.sqrt (m:ℝ) / (M:ℝ) := by
      gcongr
      exact level_small hm
    _ = ε * (m:ℝ) / M := by
      rw [show K * (ε / K * Real.sqrt (m:ℝ)) * Real.sqrt (m:ℝ) = ε * Real.sqrt (m:ℝ)^2
        by field_simp, Real.sq_sqrt (Nat.cast_nonneg _)]
    _ ≤ ε := (div_le_iff₀ hm'').mpr (mul_le_mul_of_nonneg_left hm' he.le)

end Refine

theorem energy_raw {D : ℕ} (hD : 0 < D) (w₀ w : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ b ∈ unitsOf (gtW w),
    (𝔼 r ∈ primeMods m, energy (H w m) (Y w m) r (bal w b m)) ≤
    (10^13 * |raw D (Y w m) (gtW w₀) (level m) (T w₀ m) (H w m) (bal w b m)| + ε) *
      (H w m:ℝ) * (Y w m:ℝ)^2 := by
  filter_upwards [primeMods_count, nu_prime_lower w₀, bal_log w, Refine.cost_small hD he,
    eventually_ge_atTop (gtW w), eventually_ge_atTop (2 * gtW w₀),
    eventually_ge_atTop D] with m hP hu hb hc hw hw₀ hDm b hbw
  have hm : 1 ≤ m := hD.trans_le hDm
  have hR : 2 * gtW w₀ ≤ R m := hw₀.trans (Nat.le_self_pow (by decide : 3 ≠ 0) m)
  have hW : 0 < gtW w₀ := TZPS.primorial_pos _
  obtain ⟨hn, hmy, hs⟩ := Refine.scales hm hw
  have hd := hDm.trans hmy
  have hf : ∀ x, x ∉ seg (H w m) → bal w b m x = 0 := fun x hx => by simp [bal, hx]
  have hB : 0 ≤ 100 * Real.log (m:ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hm))
  refine le_trans (Refine.energy_full hW hR hP hu hn hD hd hs hf) ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (Refine.full_raw hn (hD.trans_le hd) hD hW hB (hb b hbw)) (by norm_num)).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (hc _ hmy)

end GBDiag
