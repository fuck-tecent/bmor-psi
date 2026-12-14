import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarTriGeom

/- BrickAuxStarTriLive -/
section

/-! Enclosing the third exponent in integer millionths. The lower and
upper cutoffs are rounded in opposite directions. -/
namespace EXBrick.Star.Tri

private theorem ceil_scaled (u y : ℕ) :
    800*u ≤ (2400+y)*((800*u+2399+y)/(2400+y)) := by
  have hm := Nat.mod_lt (800*u+2399+y) (by omega : 0 < 2400+y)
  have hd := Nat.mod_add_div (800*u+2399+y) (2400+y)
  omega

theorem live {lo : ℕ → ℕ} {i j y : ℕ} {a b t : ℝ}
    (ha : mem lo i a) (hb : mem lo j b) (hf : fail a b t)
    (hgt : (y:ℝ)/800*t < 0.5949-a-b-3*t) :
    2*(L lo i j+56910) < 9*lo (j+1) ∧
    (lowT lo i j:ℝ)/10^6 ≤ t ∧ t ≤ (upT lo i j y:ℝ)/10^6 := by
  obtain ⟨_,_,htb,ht,hpos,hgap,_⟩ := hf
  have hl : (L lo i j : ℝ) ≤ 10^6*(0.5949-a-b) := by
    rw [L, Nat.cast_max]
    refine max_le (by norm_num; linarith only [ht,hpos]) ?_
    by_cases h : lo (i+1) + lo (j+1) ≤ 594900
    · rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      push_cast
      linarith only [ha.2,hb.2]
    · rw [show 594900-lo (i+1)-lo (j+1) = 0 by omega, Nat.cast_zero]
      linarith only [ht,hpos]
  have hlt : 2 * ((L lo i j:ℝ)+56910) < 9 * (10^6*t) := by
    linarith only [hl,hgap]
  refine ⟨?_,?_,?_⟩
  · have h : 2 * ((L lo i j:ℝ)+56910) < 9 * (lo (j+1):ℝ) := by
      linarith only [hlt,htb,hb.2]
    exact_mod_cast h
  · have h : (lowT lo i j : ℝ) * 9 ≤ 2*((L lo i j:ℝ)+56910) := by
      exact_mod_cast Nat.div_mul_le_self (2*(L lo i j+56910)) 9
    linarith only [h,hlt]
  · have hu : 10^6*(0.5949-a-b) ≤ (U lo i j:ℝ) := by
      have h : (594900:ℝ) ≤ (U lo i j:ℝ) + lo i + lo j := by
        exact_mod_cast (show 594900 ≤ U lo i j + lo i + lo j by unfold U; omega)
      linarith only [ha.1,hb.1,h]
    rw [upT, Nat.cast_min, le_div_iff₀ (by positivity)]
    refine le_min (by linarith only [htb,hb.2]) ?_
    have h : 800*(U lo i j:ℝ) ≤
        (2400+(y:ℝ))*(((800*U lo i j+2399+y)/(2400+y):ℕ):ℝ) := by
      exact_mod_cast ceil_scaled (U lo i j) y
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2400+(y:ℝ))
    linarith only [h,hgt,hu]

end EXBrick.Star.Tri

end
