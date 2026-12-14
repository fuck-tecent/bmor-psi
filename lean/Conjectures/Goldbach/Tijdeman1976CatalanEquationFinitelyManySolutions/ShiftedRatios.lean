import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Approximation

namespace TijdemanApproximation

private lemma successor_power_gap {z : ℝ} (hz : 1 ≤ z) {e : ℕ} (he : 2 ≤ e) :
    z^e+2 ≤ (z+1)^e := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have hm : 1 ≤ m := by omega
  have hup := pow_le_pow_right₀ (by linarith : 1 ≤ z+1) hm
  rw [pow_one] at hup
  have hc := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ z) (by linarith : z ≤ z+1) m) (by linarith : 0 ≤ z)
  rw [pow_succ, pow_succ]
  linarith

theorem shifted_ratios {x y : ℝ} {p q : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (he : x^p = y^q+1) :
    let R := (x-1)^p/(y+1)^q
    let U := x^p/(y+1)^q
    let V := (x-1)^p/y^q
    (0 < R ∧ R < 1 ∧ min x (y+1)*(1-R) ≤ (p:ℝ)+q) ∧
    (0 < U ∧ U < 1 ∧ (y+1)*(1-U) ≤ q) ∧
    (0 < V ∧ V < 1 ∧ x*(1-V) ≤ p) := by
  let W := x-1
  let Y := y+1
  let k := min x Y
  have hW : 1 ≤ W := by dsimp [W]; linarith
  have hX : 0 < x := by linarith
  have hY : 0 < Y := by dsimp [Y]; linarith
  have hy₀ : 0 < y := by linarith
  have hk : 0 ≤ k := le_min hX.le hY.le
  have hxy := successor_power_gap (by linarith : 1 ≤ y) (by omega : 2 ≤ q)
  have hwx := successor_power_gap hW (by omega : 2 ≤ p)
  rw [show W + 1 = x by dsimp [W]; ring] at hwx
  have hU : x^p < Y^q := by dsimp [Y]; linarith only [hxy,he]
  have hV : W^p < y^q := by linarith only [hwx,he]
  have hR : W^p < Y^q := hV.trans (by dsimp [Y]; linarith only [hxy])
  have hYpow := pow_pos hY q
  have hXpow := pow_pos hX p
  have hypow := pow_pos hy₀ q
  have hWpow := pow_pos (lt_of_lt_of_le zero_lt_one hW) p
  have xEst (j : ℝ) (hj : 0 ≤ j) (hjx : j ≤ x) :
      j*(x^p-W^p) ≤ p*x^p :=
    scaled_power_gap (by linarith) (by dsimp [W]; linarith) hj
      (by simpa [W] using hjx) p
  have yEst (j : ℝ) (hj : 0 ≤ j) (hjy : j ≤ Y) :
      j*(Y^q-y^q) ≤ q*Y^q :=
    scaled_power_gap hy₀.le (by dsimp [Y]; linarith) hj
      (by simpa [Y] using hjy) q
  change (0 < W^p/Y^q ∧ W^p/Y^q < 1 ∧ k*(1-W^p/Y^q) ≤ _) ∧
    (0 < x^p/Y^q ∧ x^p/Y^q < 1 ∧ Y*(1-x^p/Y^q) ≤ _) ∧
    (0 < W^p/y^q ∧ W^p/y^q < 1 ∧ x*(1-W^p/y^q) ≤ _)
  refine ⟨⟨div_pos hWpow hYpow, (div_lt_one hYpow).mpr hR, ?_⟩,
    ⟨div_pos hXpow hYpow, (div_lt_one hYpow).mpr hU, ?_⟩,
    ⟨div_pos hWpow hypow, (div_lt_one hypow).mpr hV, ?_⟩⟩
  · have ex := xEst k hk (min_le_left _ _)
    have ey := yEst k hk (min_le_right _ _)
    have hpx := mul_le_mul_of_nonneg_left hU.le (Nat.cast_nonneg (α := ℝ) p)
    rw [← div_self hYpow.ne', ← sub_div, ← mul_div_assoc, div_le_iff₀ hYpow]
    rw [he] at ex hpx
    linarith only [ex,ey,hpx,he,hk]
  · have ey := yEst Y hY.le le_rfl
    rw [← div_self hYpow.ne', ← sub_div, ← mul_div_assoc, div_le_iff₀ hYpow]
    rw [he]
    linarith only [ey,hY]
  · have ex := xEst x hX.le le_rfl
    have hdiv : W^p/x^p ≤ W^p/y^q :=
      div_le_div_of_nonneg_left hWpow.le hypow (by linarith only [he])
    calc x*(1-W^p/y^q) ≤ x*(1-W^p/x^p) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hdiv 1) hX.le
         _ ≤ p := by
          rw [← div_self hXpow.ne', ← sub_div, ← mul_div_assoc, div_le_iff₀ hXpow]
          exact ex

end TijdemanApproximation
