import Mathlib
open Real Filter Set
open scoped Topology
namespace SineWindow
noncomputable section

def liftPos (y : ℝ) := 1 + smoothTransition y * (y-1)

lemma liftPos_pos (y : ℝ) : 0 < liftPos y := by
  unfold liftPos
  by_cases h : 0 < y
  · nlinarith [smoothTransition.pos_of_pos h,smoothTransition.le_one y]
  rw [smoothTransition.zero_of_nonpos (le_of_not_gt h)]
  norm_num

lemma liftPos_eq {y : ℝ} (h : 1 ≤ y) : liftPos y = y := by
  unfold liftPos
  rw [smoothTransition.one_of_one_le h]
  ring

lemma liftPos_smooth (n : ℕ) : ContDiff ℝ n liftPos := by
  have hs : ContDiff ℝ n smoothTransition := smoothTransition.contDiff
  unfold liftPos
  fun_prop

def phase (y : ℝ) := y*(1-log (liftPos y / (2*π)))

lemma phase_smooth (n : ℕ) : ContDiff ℝ n phase := by
  have hp (y : ℝ) : liftPos y / (2*π) ≠ 0 := (div_pos (liftPos_pos _) (by positivity)).ne'
  have hl := liftPos_smooth n
  unfold phase
  fun_prop

lemma phase_d {y : ℝ} (hy : 1 < y) : deriv phase y = -log (y/(2*π)) := by
  have hp : 0 < y := by linarith
  have hl := ((hasDerivAt_id' y).div_const (2*π)).log (by positivity)
  have hd := (hasDerivAt_id' y).fun_mul (hl.const_sub 1)
  have e : phase =ᶠ[𝓝 y] fun t : ℝ => t*(1-log (t/(2*π))) := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    unfold phase
    rw [liftPos_eq ht.le]
  rw [e.deriv_eq,hd.deriv]
  field_simp
  ring

lemma phase_d2 {y : ℝ} (hy : 1 < y) : iteratedDeriv 2 phase y = -(1/y) := by
  have hp : 0 < y := by linarith
  have hl := ((hasDerivAt_id' y).div_const (2*π)).log (by positivity)
  have e : deriv phase =ᶠ[𝓝 y] fun t : ℝ => -log (t/(2*π)) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using phase_d ht
  rw [iteratedDeriv_succ,iteratedDeriv_one,e.deriv_eq,hl.fun_neg.deriv]
  field_simp

lemma phase_d3 {y : ℝ} (hy : 1 < y) : iteratedDeriv 3 phase y = 1/y^2 := by
  have hp : 0 < y := by linarith
  have e : iteratedDeriv 2 phase =ᶠ[𝓝 y] fun t : ℝ => -(1/t) := by
    filter_upwards [eventually_gt_nhds hy] with t ht using phase_d2 ht
  rw [iteratedDeriv_succ,e.deriv_eq,((hasDerivAt_const y (1:ℝ)).fun_div (hasDerivAt_id' y) hp.ne').fun_neg.deriv]
  ring

lemma phase_d4 {y : ℝ} (hy : 1 < y) : iteratedDeriv 4 phase y = -2/y^3 := by
  have hp : 0 < y := by linarith
  have e : iteratedDeriv 3 phase =ᶠ[𝓝 y] fun t : ℝ => 1/t^2 := by
    filter_upwards [eventually_gt_nhds hy] with t ht using phase_d3 ht
  rw [iteratedDeriv_succ,e.deriv_eq,((hasDerivAt_const y (1:ℝ)).fun_div (hasDerivAt_pow 2 y) (by positivity)).deriv]
  norm_num
  field_simp

lemma phase_bounds {X y : ℝ} (hX : 16 ≤ X) (hy : y ∈ Icc (π*X) (π*X+3*π*X)) :
    (5/(28*π*X) ≤ -iteratedDeriv 2 phase y ∧
      -iteratedDeriv 2 phase y ≤ 5/(3*π*X)) ∧
    (∀ j : ℕ, 3 ≤ j → j ≤ 4 → |iteratedDeriv j phase y| ≤ 4*X^((1:ℤ)-(j:ℤ))) := by
  have xp : 0 < X := by linarith
  have hπ : X ≤ π*X := le_mul_of_one_le_left xp.le (by linarith [Real.pi_gt_three])
  have hxy := hπ.trans hy.1
  have hy' : 1 < y := by linarith
  have yp : 0 < y := by linarith
  constructor
  · rw [phase_d2 hy',neg_neg]
    constructor
    · rw [div_le_div_iff₀ (by positivity) yp]
      linarith [hy.2]
    · rw [div_le_div_iff₀ yp (by positivity)]
      linarith [hy.1]
  intro j h3 h4
  interval_cases j
  · rw [phase_d3 hy',abs_of_pos (by positivity)]
    norm_num
    field_simp
    nlinarith [pow_le_pow_left₀ xp.le hxy 2]
  · rw [phase_d4 hy',abs_div,abs_of_pos (pow_pos yp 3)]
    norm_num
    field_simp
    linarith [pow_le_pow_left₀ xp.le hxy 3,pow_pos xp 3]

end
end SineWindow
