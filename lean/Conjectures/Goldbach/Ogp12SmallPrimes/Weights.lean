import Conjectures.Goldbach.Ogp12SmallPrimes.Mesh
import Conjectures.Goldbach.Ogp12SmallPrimes.Abel

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (moduli tau one_le_tau log_large)
noncomputable section

def Bound (θ J C E : ℝ) (S : ℕ → Prop) : Prop := ∃ K X₀ : ℝ, 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
  ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X ^ E → S b →
  ∀ c : ℕ → ℕ, ∀ y : ℕ → ℝ, (∀ q ∈ moduli X θ, 0 ≤ y q ∧ y q ≤ X) →
  (∑ q ∈ moduli X θ, tau q ^ C * discrepancy b (y q) q (c q)) ≤
    K * X / Real.log X ^ J / Real.sqrt b

variable {θ E J C X : ℝ} {b : ℕ}

lemma weight_budget (hx : 1 < X) (hl : 1 ≤ Real.log X) (hb : 1 ≤ b)
    (hbx : (b : ℝ) ≤ Real.log X ^ E) (j : ℕ) (hj : J + E / 2 ≤ j) :
    2 * X / Real.log X ^ j ≤ 2 * X / Real.log X ^ J / Real.sqrt b := by
  have hl0 := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    _ ≤ Real.log X ^ J * Real.sqrt (Real.log X ^ E) := by gcongr
    _ = Real.log X ^ (J + E / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hl0.le, Real.rpow_add hl0, mul_one_div]
    _ ≤ _ := by simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hl hj

theorem weighted {S : ℕ → Prop} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (hE : 0 ≤ E)
    (h : Endpoint ((θ + 1 / 8) / 2) (2 * E) S) (J C : ℝ) : Bound θ J C E S := by
  let ξ := (θ + 1 / 8) / 2
  have hξ : 0 < ξ := by unfold ξ; linarith
  have hξ' : ξ < 1 / 8 := by unfold ξ; linarith
  have hle : θ ≤ 8 * ξ * ξ := by unfold ξ; nlinarith [sq_nonneg (8 * θ - 1)]
  let j := ⌈J + E / 2⌉₊
  obtain ⟨k, hk⟩ := cap_moment hθ (by linarith) (C + C)
  let m := k + j
  have hmesh := mesh hθ (show θ ≤ 8 * ξ by unfold ξ; linarith) (by positivity)
    (by linarith) hξ.le hle hE h (m + j)
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    (((eventually_gt_atTop 1).and (log_large 1)).and (hk.and hmesh))
  refine ⟨2, X₀, by norm_num, ?_⟩
  intro X hX b hb hbx hS c y hy
  obtain ⟨⟨hx, hl⟩, htot, he⟩ := hX₀ X hX
  obtain ⟨B, hB, hbound⟩ := he b hb hbx hS c
  have hlog := Real.log_pos hx
  have hx0 : 0 < X := by linarith
  calc
    _ ≤ Real.log X ^ m * (∑ q ∈ moduli X θ, B q) +
        (∑ q ∈ moduli X θ, tau q ^ (C + C) * cap X q) / Real.log X ^ m := by
      rw [mul_sum, sum_div, ← sum_add_distrib]
      refine sum_le_sum fun q hq => ?_
      have ht := zero_lt_one.trans_le (one_le_tau (mem_Icc.mp hq).1)
      obtain ⟨hcap, hcover⟩ := hB q hq
      have hB0 : 0 ≤ B q := (abs_nonneg _).trans (hcover 0 le_rfl hx0.le)
      have hd : discrepancy b (y q) q (c q) ≤ B q := discrepancy_le hb hB0 q (c q)
        (fun t ht hty => hcover t ht (hty.trans (hy q hq).2))
      rw [Real.rpow_add ht, ← sq]
      exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ tau q ^ C)).trans
        (split_weight (by positivity) hB0 hcap (by positivity))
    _ ≤ Real.log X ^ m * (X / Real.log X ^ (m + j)) + X * Real.log X ^ k / Real.log X ^ m := by
      exact add_le_add (mul_le_mul_of_nonneg_left hbound (by positivity))
        (div_le_div_of_nonneg_right htot (by positivity))
    _ = 2 * X / Real.log X ^ j := by
      rw [pow_add (Real.log X) m j, pow_add (Real.log X) k j]
      field_simp
      ring
    _ ≤ _ := weight_budget hx hl hb hbx j (Nat.le_ceil _)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
