import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrCellDefs

/-! Exact real capacities for the three factors of the moving-residue level. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Filter
open Wang2.Pack (Weight)
namespace MR

abbrev RateReady (H : ℕ) := R6Large H

theorem rate_ready : ∀ᶠ H : ℕ in atTop, RateReady H := r6_large

structure Capacity (ε : ℝ) (H N : ℕ) (x : Shell) (q w k : ℝ) : Prop where
  qp : 1 ≤ q
  wp : 1 ≤ w
  kp : 1 ≤ k
  prod : q*w*k = x.D
  qhi : q ≤ (H : ℝ)^(r6Log H N - 0.00025)
  whi : w ≤ (H : ℝ)^(theta ε - r6Log H N + 0.00025 - (0.1964 - 0.5*ε))
  khi : k ≤ (H : ℝ)^(0.1964 - 0.5*ε)

private theorem cut_capacity {D U V : ℝ} (hd : 1 ≤ D) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (h : D ≤ U * V) :
    ∃ a b : ℝ, 1 ≤ a ∧ a ≤ U ∧ 1 ≤ b ∧ b ≤ V ∧ a * b = D := by
  rcases le_total D U with hl | hl
  · exact ⟨D, 1, hd, hl, le_rfl, hv, mul_one _⟩
  have hp := zero_lt_one.trans_le hu
  exact ⟨U, D / U, hu, le_rfl, (one_le_div hp).mpr hl,
    (div_le_iff₀ hp).mpr (h.trans_eq (mul_comm _ _)), mul_div_cancel₀ _ hp.ne'⟩

variable {ε : ℝ} {H M N : ℕ} {x : Shell} {B α : Weight}

theorem capacity (h : Site ε H x) (g : Rect H M N x B α) :
    ∃ q w k : ℝ, Capacity ε H N x q w k := by
  have hh : 1 ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by have := h.big; omega)
  have hp := zero_lt_one.trans_le hh
  let q₀ := r6Log H N - 0.00025
  let k₀ := 0.1964 - 0.5*ε
  let w₀ := theta ε - r6Log H N + 0.00025 - k₀
  have hq : 1 ≤ (H : ℝ)^q₀ := Real.one_le_rpow hh (by unfold q₀; linarith only [g.nlo])
  have hk : 1 ≤ (H : ℝ)^k₀ := Real.one_le_rpow hh (by unfold k₀; linarith only [h.small])
  have hw : 1 ≤ (H : ℝ)^w₀ := by
    have ht : 0.54 ≤ theta ε := le_max_left _ _
    exact Real.one_le_rpow hh (by unfold w₀ k₀; linarith only [ht, g.nhi, h.pos])
  have ht : x.D ≤ (H : ℝ)^q₀ * ((H : ℝ)^w₀ * (H : ℝ)^k₀) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp, show q₀ + (w₀ + k₀) = theta ε by
      unfold q₀ w₀; ring]
    exact h.total
  obtain ⟨q, b, hq', uq, hb, ub, eq⟩ :=
    cut_capacity h.level hq (one_le_mul_of_one_le_of_one_le hw hk) ht
  obtain ⟨w, k, hw', uw, hk', uk, eb⟩ := cut_capacity hb hw hk ub
  exact ⟨q, w, k, hq', hw', hk', by rw [mul_assoc, eb, eq], uq, uw, uk⟩

end MR
end
