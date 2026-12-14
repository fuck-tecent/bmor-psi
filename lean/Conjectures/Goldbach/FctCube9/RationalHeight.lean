import Conjectures.Goldbach.FctCube9.RationalGCD

namespace FctCube9.Rational

def H (u v : ℤ) := max |u| v

private theorem height_large {d u v : ℤ} (hd : Cases d) (hv : 0 < v)
    (hu : 27*v ≤ u) : H u v ^ 4 ≤ 7 * H (N d u v) (D d u v) := by
  have hu0 : 0 < u := by omega
  have hH : H u v = u := by
    unfold H
    rw [abs_of_pos hu0,max_eq_left (by omega)]
  have hs : (27*v)^2*u^2 ≤ u^2*u^2 := by gcongr
  have ht : (27*v)^3*u ≤ u^3*u := by gcongr
  have ha : d^2 ≤ 9 := by rcases hd with rfl|rfl|rfl <;> decide
  have hb : -27 ≤ d^3 := by rcases hd with rfl|rfl|rfl <;> decide
  have ha' := mul_le_mul_of_nonneg_right ha (show 0 ≤ u^2*v^2 by positivity)
  have hb' := mul_le_mul_of_nonneg_right hb (show 0 ≤ u*v^3 by positivity)
  have hn : u^4 ≤ 2 * N d u v := by
    unfold N
    linarith only [hs,ht,ha',hb',show 0 ≤ d^4*v^4 by positivity,show 0 ≤ u^4 by positivity]
  have hn' : N d u v ≤ H (N d u v) (D d u v) :=
    le_trans (le_abs_self _) (le_max_left _ _)
  rw [hH]
  linarith only [hn,hn',show 0 ≤ u^4 by positivity]

private theorem height_small {d u v : ℤ} (hd : Cases d) (hv : 0 < v)
    (hu : u ≤ 27*v) (hD : 0 ≤ D d u v) : H u v ^ 4 ≤ 7 * H (N d u v) (D d u v) := by
  have ha : 1 ≤ d^2 := by rcases hd with rfl|rfl|rfl <;> decide
  have he : 3*H u v^2 ≤ 3*u^2 + 9*d^2*v^2 := by
    unfold H
    rcases le_total |u| v with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg u,sq_nonneg v,mul_le_mul_of_nonneg_right ha (sq_nonneg v)]
    · rw [max_eq_left h,sq_abs]
      linarith only [show 0 ≤ d^2*v^2 by positivity]
  have he' : v*(3*H u v^2)^2 ≤ v*(3*u^2 + 9*d^2*v^2)^2 := by gcongr
  rw [show v*(3*u^2+9*d^2*v^2)^2 = v*N d u v+2*u*D d u v by unfold N D F; ring] at he'
  let M := H (N d u v) (D d u v)
  have hn : N d u v ≤ M := le_trans (le_abs_self _) (le_max_left _ _)
  have hd' : D d u v ≤ M := le_max_right _ _
  have hh := mul_le_mul_of_nonneg_right hu hD
  apply le_of_mul_le_mul_left _ hv
  change v*H u v^4 ≤ v*(7*M)
  linarith only [he',hh,mul_le_mul_of_nonneg_left hn hv.le,
    mul_le_mul_of_nonneg_left hd' hv.le,mul_nonneg hv.le (le_trans hD hd')]

theorem height_bound {d u v y : ℤ} (hd : Cases d) (hv : 0 < v)
    (hs : y^2 = F d u v) : H u v ^ 4 ≤ 7 * H (N d u v) (D d u v) := by
  rcases le_total u (27*v) with h|h
  · apply height_small hd hv h
    unfold D
    rw [← hs]
    positivity
  · exact height_large hd hv h

end FctCube9.Rational
