import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WindowFacts
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CubicFourier
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CubicDelta

/-! Energy of the approximation error in a single good window. -/
noncomputable section
namespace ShortAP.Window
open Finset
open scoped BigOperators

variable {q : ℕ} [NeZero q] {σ : ℝ} {w f d : ZMod q → ℝ}

theorem T_sq {g : ZMod q → ℝ} (hg : ∀ ξ, ‖hat g ξ‖ ≤ σ) :
    (𝔼 z, (T g z)^2) ≤ σ^2 * energy g := by
  rw [← parseval, energy_eq, mul_sum]
  refine sum_le_sum fun ξ _ => ?_
  rw [norm_hat_T]
  calc
    _ = ‖hat g ξ‖^2 * ‖hat g ξ‖^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hg _) _) (by positivity)

theorem energy_cost (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (hf : ∀ x, 0 ≤ f x) (hfw : ∀ x, f x ≤ w x)
    (hd : ∀ x, 0 ≤ d x) (hd' : ∀ x, d x ≤ 1)
    (hw : energy (Δ w) ≤ σ^4) (hg : ∀ ξ, ‖hat (f-d) ξ‖ ≤ σ) :
    energy (f-d)^2 ≤ 3000*σ + 3*signedT w f := by
  have hEf : energy f ≤ 2^4 := (energy_mono hf hfw).trans (energy_shift hs hs' hw)
  have hEg : energy (f-d) ≤ 3^4 := energy_sub hEf (bounded_energy hd hd')
  have hl1 := hat_T_sub_l1 hEf hEg (bounded_sq hd hd')
  have hu := norm_hat_Δ_T_le hs hw hEf
  have hchange := signed_change (u := T f) (v := T (f-d)) (M := 8) (L := 19)
    hs hw (by norm_num) (by norm_num) hu hl1
  have hsq : (𝔼 z, T (f-d) z ^ 2) ≤ 81*σ := by
    refine (T_sq hg).trans ?_
    calc
      _ ≤ σ^2 * 3^4 := mul_le_mul_of_nonneg_left hEg (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_of_le_one_right hs hs']
  have hdom (z : ZMod q) : |(f-d) z| ≤ w z + 1 := by
    rw [Pi.sub_apply, abs_le]
    constructor <;> linarith [hd z, hd' z, hf z, hfw z]
  have hm : density (fun z => w z + 1) ≤ 3 := by
    rw [density, expect_add_distrib, Fintype.expect_const]
    have h := density_le hs hs' hw
    unfold density at h
    linarith
  refine (weighted (f := f-d) (w := fun z => w z + 1) (T (f-d)) hdom).trans ?_
  have hn : 0 ≤ 𝔼 z, (w z + 1) * (T (f-d) z)^2 :=
    expect_nonneg fun z _ => mul_nonneg ((abs_nonneg _).trans (hdom z)) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right hm hn).trans ?_
  simp only [add_mul, one_mul, expect_add_distrib, signedT]
  linarith

end ShortAP.Window
