import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace SignedArcs

theorem rat_deep_arc_dirichlet (x X P : ℝ) {N : ℕ}
    (hX : 0 < X) (hP : 0 < P) (hN : 0 < N)
    (hwidth : X ≤ 2*P*((N : ℝ)+1))
    (hout : ∀ q : ℚ, (q.den : ℝ) ≤ P →
      2 * P / ((q.den : ℝ) * X) < |x - (q : ℝ)|) :
    ∃ q : ℚ, P < (q.den : ℝ) ∧ q.den ≤ N ∧
      |x - (q : ℝ)| ≤ 1 / (q.den : ℝ)^2 := by
  obtain ⟨q, he, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le x hN
  have hp : 0 < (q.den : ℝ) := by exact_mod_cast q.pos
  have hn : 0 < (N : ℝ) + 1 := by positivity
  have he' : |x - (q : ℝ)| ≤ 1 / (((N : ℝ)+1) * (q.den : ℝ)) := by
    push_cast at he
    exact he
  refine ⟨q, lt_of_not_ge (fun h => ?_), hq, he'.trans ?_⟩
  · apply (not_le_of_gt (hout q h))
    apply he'.trans
    apply (div_le_div_iff₀ (mul_pos hn hp) (mul_pos hp hX)).mpr
    have hh := mul_le_mul_of_nonneg_right hwidth hp.le
    nlinarith only [hh]
  · apply one_div_le_one_div_of_le (sq_pos_of_pos hp)
    rw [pow_two]
    apply mul_le_mul_of_nonneg_right _ hp.le
    have : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hq
    linarith

theorem rat_deep_arc_dirichlet_floor (x X P : ℝ) (hP : 0 < P)
    (hX : P ≤ X)
    (hout : ∀ q : ℚ, (q.den : ℝ) ≤ P →
      2 * P / ((q.den : ℝ) * X) < |x - (q : ℝ)|) :
    ∃ q : ℚ, P < (q.den : ℝ) ∧ (q.den : ℝ) ≤ X/P ∧
      |x - (q : ℝ)| ≤ 1 / (q.den : ℝ)^2 := by
  let N := ⌊X/P⌋₊
  have hdiv : 1 ≤ X/P := (le_div_iff₀ hP).2 (by simpa using hX)
  have hN : 0 < N := by
    change 0 < ⌊X/P⌋₊
    exact Nat.floor_pos.mpr hdiv
  have hNbig : X/P < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hwidth := (div_lt_iff₀ hP).1 hNbig
  have hX' := hP.trans_le hX
  have hP' := mul_pos hP (show 0 < (N : ℝ)+1 by positivity)
  obtain ⟨q, hqP, hqN, he⟩ := rat_deep_arc_dirichlet x X P hX' hP hN
    (by nlinarith only [hwidth, hP']) hout
  exact ⟨q, hqP, (Nat.cast_le.mpr hqN).trans (Nat.floor_le (by positivity)), he⟩

end SignedArcs
