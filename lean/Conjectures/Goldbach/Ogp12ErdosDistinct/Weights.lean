import Conjectures.Goldbach.Ogp12ErdosDistinct.Mesh

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter
noncomputable section

def Weighted (θ J C : ℝ) : Prop := ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ (c : ℕ → ℕ) (y : ℕ → ℝ), (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
    ∑ q ∈ moduli X θ, tau q ^ C * err (y q) q (c q) ≤ K * X / Real.log X ^ J

lemma split_weight {w e b T : ℝ} (hw : 0 ≤ w) (he : 0 ≤ e) (hb : e ≤ b) (ht : 0 < T) :
    w * e ≤ T * e + w ^ 2 * b / T := by
  have hb' := he.trans hb
  rcases le_total w T with h | h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h he) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ ht).mpr ?_)
    rw [mul_right_comm, sq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h hw) hb he (by positivity)

theorem weighted_of_varying {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (h : Varying θ)
    (J C : ℝ) : Weighted θ J C := by
  let j := ⌈J⌉₊
  obtain ⟨k, hk⟩ := moments (C + C)
  let m := k + j
  have hev : ∀ᶠ X : ℝ in atTop, ∀ (c : ℕ → ℕ) (y : ℕ → ℝ),
      (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
      ∑ q ∈ moduli X θ, tau q ^ C * err (y q) q (c q) ≤ 2 * X / Real.log X ^ J := by
    filter_upwards [eventually_gt_atTop 1, log_large 1, hk, h (m + j)] with X hx hl ht he
    intro c y hy
    obtain ⟨hq, hqX⟩ := modulus_range hx.le hθ hθ'
    have htotal := ht _ hq hqX c
    have hlog : 0 < Real.log X := by linarith
    have hx' : 0 < X := by linarith
    calc
      _ ≤ Real.log X ^ m * (∑ q ∈ moduli X θ, err (y q) q (c q)) +
          (∑ q ∈ moduli X θ, tau q ^ (C + C) * total X q (c q)) / Real.log X ^ m := by
        rw [mul_sum, sum_div, ← sum_add_distrib]
        refine sum_le_sum fun q hq => ?_
        have hq' := (mem_Icc.mp hq).1
        have hτ := lt_of_lt_of_le zero_lt_one (one_le_tau hq')
        rw [Real.rpow_add hτ, ← sq]
        exact split_weight (by positivity) (abs_nonneg _)
          (err_le_total hq' _ (hy q hq).1 (hy q hq).2) (by positivity)
      _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + X * Real.log X ^ k / Real.log X ^ m := by
        exact add_le_add (mul_le_mul_of_nonneg_left (he c y hy) (by positivity))
          (div_le_div_of_nonneg_right htotal (by positivity))
      _ = 2 * X / Real.log X ^ j := by
        rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
        field_simp
        ring
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl (Nat.le_ceil J)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hev
  exact ⟨2, X₀, by norm_num, hX₀⟩

theorem weighted_of_endpoint (h : ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 8 → Endpoint ξ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1/8) (J C : ℝ) : Weighted θ J C := by
  let ξ := (θ + 1/8) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : ξ < 1 / 8 := by unfold ξ; linarith
  have hη : 0 < 8 * ξ := by positivity
  have hle : θ ≤ 8 * ξ * ξ := by unfold ξ; nlinarith [sq_nonneg (8 * θ - 1)]
  exact weighted_of_varying hθ (by linarith)
    (varying_of_endpoint hθ (by linarith) hη (by linarith) hξ.le hle (h ξ hξ hξ')) J C

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
