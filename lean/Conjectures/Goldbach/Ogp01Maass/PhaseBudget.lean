import Conjectures.Goldbach.Ogp01Maass.PhaseGrid
import Conjectures.Goldbach.Ogp01Maass.GridScale

namespace MaassReduction.Harcos
open Finset DeltaShift

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
lemma avg_budget {x k d q : ℝ} (hx : 4000 ≤ x) (hk : 0 < k) (hK : k ≤ x)
    (hd : 0 < d) (hD : d ≤ x) (hq : x^254 ≤ q) :
    6*x^216 + 2*(k*d/Real.sqrt q)*x^216*x^259 ≤ 2*x^392 := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := hk.trans_le hK
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hs : x^127 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) hq0.le, ← pow_mul]
    exact hq
  have h₂ : 2*(k*d/Real.sqrt q)*x^216*x^259 ≤ 2*x^391 := by
    calc
      _ ≤ 2*(x*x/x^127)*x^216*x^259 := by gcongr
      _ = 2*x^350 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by decide)) (by norm_num)
  have h₁ : x^216 ≤ x^391 := pow_le_pow_right₀ hx1 (by decide)
  rw [show (392:ℕ) = 391+1 from rfl,pow_succ x 391]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (show 4 ≤ x by linarith)
    (show 0 ≤ x^391 by positivity)]

lemma phase_budget {R D : ℕ} (hR : 4000 ≤ R) (hpos : 1 ≤ D) (hD : D ≤ 6*R^430)
    (c : ℤ → ℂ)
    (h : ∀ q m : ℕ, 0 < q → ‖evaluate D c q m‖ ≤ 2*(R:ℝ)^432)
    (hav : ∀ q : ℕ, q.Prime → R^254 < q → q ≤ R^257 →
      ‖average q (evaluate D c q)‖ ≤ 2*(R:ℝ)^392) : ‖c 0‖ ≤ 2*(R:ℝ)^394 := by
  let t := fun n => c n / 2
  have he (q m : ℕ) : evaluate D t q m = evaluate D c q m / 2 := by
    unfold evaluate t
    rw [sum_div]
    exact sum_congr rfl fun _ _ => div_mul_eq_mul_div _ _ _
  have ha (q : ℕ) (hq : 0 < q) : average q (evaluate D t q) = average q (evaluate D c q) / 2 := by
    rw [quadrature D t hq,quadrature D c hq,sum_div]
  have hiff (z : ℂ) (x : ℝ) : ‖z/2‖ ≤ x ↔ ‖z‖ ≤ 2*x := by
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  apply (hiff _ _).mp
  refine grid_budget (b := 1) hR one_ne_zero hpos hD t ?_ ?_
  · intro q m hq
    rw [he,hiff]
    exact h q m hq
  · intro q hp hl hu _
    rw [ha q hp.pos,hiff]
    exact hav q hp hl hu

end MaassReduction.Harcos
