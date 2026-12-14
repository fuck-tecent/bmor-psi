import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Block
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.Twists

namespace SpBWA
open SpBW Finset Real

theorem coeff_le (q : ℕ) (hq : 1 ≤ q) : ‖(c q : ℂ)‖ ≤ 1 := by
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [Complex.norm_real,Real.norm_eq_abs,c,abs_div,Nat.abs_cast]
  exact div_le_one_of_le₀ ((show |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one).trans ht) (by linarith)

set_option maxHeartbeats 800000 in
theorem getApprox (gr : GR) (C : ℝ) (hc : 4 ≤ C) : ∃ K : ℝ, 1 ≤ K ∧ Approx C K := by
  obtain ⟨K, hK, h⟩ := twists gr C hc
  have hc0 : 0 < C := by linarith
  have hc1 : 1 ≤ C := by linarith
  refine ⟨68 * K * C,one_le_mul_of_one_le_of_one_le (by linarith) hc1,?_⟩
  rintro X H hx hs hb _ ⟨i,j,rfl,hi,hij,hj,hcard⟩ q a hq hQ ha β hβ
  have hx0 : 0 < X := by linarith
  have hX : 1 ≤ √X := one_le_sqrt.mpr (by linarith)
  have hH : 0 ≤ H := (sqrt_nonneg _).trans hs
  have hq' : (q:ℝ) ≤ C * X := hQ.trans ((div_le_self hH hX).trans hb)
  let W := K * log X ^ 2 * √q
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (Tw.log_large hx)))
    (one_le_sqrt.mpr (by exact_mod_cast hq))
  let f := fun m : ℕ => (w m:ℂ) * e (m * ((a:ℝ)/q))
  have he (m k : ℕ) (hm : i-1 ≤ m) (hmk : m ≤ k) (hk : k ≤ j) :
      ‖Block.E f (c q) (β*m) k‖ ≤ W * √k := by
    have hk' := (Nat.cast_le.mpr hk).trans hj
    apply h X hx q a hq hq' ha k (by omega) hk' (β*m)
    rw [abs_mul,Nat.abs_cast]
    calc
      _ ≤ (m:ℝ) := mul_le_of_le_one_left (by positivity) hβ
      _ ≤ C*X := (Nat.cast_le.mpr hmk).trans hk'
      _ ≤ _ := by nlinarith [mul_pos hc0 hx0]
  rw [Block.convertSum i j hi]
  refine (Block.total f (c q) (coeff_le q hq) β W hβ hw (i-1) j
    (by omega) (by omega) he).trans ?_
  have hlen : (j:ℝ) - ((i-1:ℕ):ℝ) ≤ C * H := by
    rw [Nat.card_Icc, show j + 1 - i = j - (i - 1) by omega, Nat.cast_sub (by omega : i-1 ≤ j)] at hcard
    exact hcard
  have hj' : √(j:ℝ) ≤ C * √X := by
    apply (Real.sqrt_le_sqrt hj).trans
    rw [sqrt_mul hc0.le]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hc0.le,by nlinarith⟩) (sqrt_nonneg _)
  calc
    _ ≤ 68 * W * (C * √X + C * H * √|β|) := by gcongr
    _ = _ := by dsimp only [W]; ring

end SpBWA
