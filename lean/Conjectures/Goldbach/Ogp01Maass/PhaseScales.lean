import Conjectures.Goldbach.Ogp01Maass.KernelConstruction
noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift Filter
open scoped ComplexConjugate

lemma phase_scales {R : ℕ} {X : ℝ} (hr : 2 ≤ (R:ℝ))
    (hl : (R:ℝ)^430 ≤ 2*X) (hu : 2*X ≤ 2*(R:ℝ)^430) :
    ⌊2*X⌋₊ ≤ 2*R^430 ∧ X^(1/10000:ℝ) ≤ (R:ℝ) ∧
      2*(R:ℝ)^394 ≤ X^(99/100:ℝ) := by
  have hr1 : 1 ≤ (R:ℝ) := by linarith
  have hx : (R:ℝ)^429 ≤ X := by
    rw [show (430:ℕ) = 429+1 from rfl,pow_succ] at hl
    linarith only [hl,mul_le_mul_of_nonneg_left hr (show 0 ≤ (R:ℝ)^429 by positivity)]
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (Nat.floor_le (by linarith [show 0 ≤ (R:ℝ)^429 by positivity] : 0 ≤ 2*X)).trans hu
  · refine (Real.rpow_le_rpow (by linarith [show 0 ≤ (R:ℝ)^429 by positivity])
      (show X ≤ (R:ℝ)^430 by linarith) (by norm_num : (0:ℝ) ≤ 1/10000)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_self_of_one_le hr1 (by norm_num)
  calc
    _ ≤ (R:ℝ)*(R:ℝ)^394 := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ ((R:ℝ)^429)^(99/100:ℝ) := by
      rw [← pow_succ',← Real.rpow_natCast_mul (by positivity),← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hx (by norm_num)

lemma phase_test : ∃ D : ℕ → ℝ, ∀ X : ℝ, 0 < X →
    Test D 2 (2*X) (right 1 X) ∧
    (∀ n : ℕ, ⌊2*X⌋₊ < n → right 1 X ((1:ℕ)* (n:ℝ)) = 0) := by
  obtain ⟨C,hC,h⟩ := transition_bound
  refine ⟨productBound C,?_⟩
  intro X hx
  have hv (x : ℝ) (he : 2*X < x) : right 1 X x = 0 := by
    have ht := right_eval one_pos hx x
    rw [one_mul] at ht
    rw [ht]
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((le_div_iff₀ hx).mpr he.le))
  constructor
  · exact ramp_product hC h (by norm_num) (by positivity) le_rfl
      (by norm_num) (by rw [abs_neg,abs_of_pos (by positivity),one_mul]; field_simp; exact le_rfl) hv
  · intro n hn
    rw [Nat.cast_one,one_mul]
    exact hv n (Nat.lt_of_floor_lt hn)

end MaassReduction.Harcos
end
