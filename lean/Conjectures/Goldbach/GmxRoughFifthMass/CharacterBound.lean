import Conjectures.Goldbach.GmxRoughFifthMass.SourceBounds

/-! Explicit-formula assembly for the fifth-root weight. The remaining
analytic construction is a single real test function for each n. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Source
open Real GoldbachR581 AlcDirectNumeric AlcDirectBridge

structure Kernel (n : ℕ) (h : ℝ → ℝ) : Prop where
  cont : Continuous h
  supp : tsupport h ⊆ Set.Icc (1/4 : ℝ) (log n)
  cubic : HasLaplaceCubicDecay h (1/4) (log n)
  sample : ∀ b : ℕ, 2 ≤ b → b < n → |h (log b) - W ((b:ℝ)/n)| ≤ 1/(n:ℝ)^2
  zero : ∀ b : ℕ, n ≤ b → h (log b) = 0
  pole : ‖laplaceTransform h 1 - (n:ℂ)‖ ≤ 2
  neg : ∀ {s : ℂ}, s.re ≤ 0 →
    ‖laplaceTransform h s‖ ≤ 61/50 * log n * Real.exp (s.re/4)
  crit : ∀ {s : ℂ}, s.re = 1/2 →
    ‖laplaceTransform h s‖ ≤ (396/25*√(n:ℝ) + 430*exp (-(log n/5))) / (35/4 + s.im^2)

private lemma exp_aux (n : ℕ) (x : ℝ) (hx : (n:ℝ) ≤ x) :
    (27182/10000 : ℝ)^n * (1+(x-n)/64)^64 ≤ exp x := by
  have h : (27182/10000 : ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
  calc
    _ ≤ exp 1 ^ n * exp ((x-n)/64)^64 := by
      have hh : 0 ≤ 1+(x-n)/64 := by linarith
      gcongr
      linarith [add_one_le_exp ((x-n)/64)]
    _ = exp x := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      congr 1
      push_cast
      ring

lemma growth {L k : ℝ} (hL : 13 ≤ L) (hk : 1/13 ≤ k) :
    L/13 * exp (13*k) ≤ exp (L*k) := by
  have h : L/13 ≤ exp ((L-13)*k) := by
    have h' := mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr hL)
    linarith [Real.add_one_le_exp ((L-13)*k)]
  exact (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring)

lemma half_log {n : ℕ} (hn : 0 < n) : exp (log n * (1/2)) = √(n:ℝ) := by
  rw [sqrt_eq_rpow, rpow_def_of_pos (by exact_mod_cast hn : (0:ℝ) < n)]

lemma raw_critical_coeff {n : ℕ} (hn : 442414 < n) :
    396/25*√(n:ℝ) + 430*exp (-(log n/5)) ≤ 159/10*√(n:ℝ) := by
  have h0 : 0 < n := by omega
  have hL := log_cut hn
  have h1 : 8000 ≤ exp (91/10) := by
    refine le_trans ?_ (exp_aux 9 _ (by norm_num))
    norm_num
  have h2 : (8000:ℝ) ≤ √(n:ℝ) * exp (log n/5) := by
    rw [← half_log h0,← exp_add]
    exact h1.trans (exp_le_exp.mpr (by linarith))
  rw [exp_neg]
  have h3 : 430 * (exp (log n/5))⁻¹ ≤ 3/50 * √(n:ℝ) := by
    rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith
  linarith

lemma auxiliary_budget {n : ℕ} (hn : 442414 < n) :
    61/50*(z n * log n) + 1 + 2 + 16/5*log n ≤ 2/5 * √(n:ℝ) := by
  have hL := log_cut hn
  have h0 : 0 < n := by omega
  have hl : 0 ≤ log n / 13 := by linarith
  have h1 : 49 ≤ exp (13*(3/10)) := by
    refine le_trans ?_ (exp_aux 3 _ (by norm_num)); norm_num
  have h2 : 660 ≤ exp (13*(1/2)) := by
    refine le_trans ?_ (exp_aux 6 _ (by norm_num)); norm_num
  have ha := (mul_le_mul_of_nonneg_left h1 hl).trans (growth hL (by norm_num))
  have hb := (mul_le_mul_of_nonneg_left h2 hl).trans (growth hL (by norm_num))
  rw [half_log h0] at hb
  have hz : 0 ≤ z n := (exp_pos _).le
  have hf := mul_le_mul_of_nonneg_right ha hz
  rw [show exp (log n * (3/10)) * z n = √(n:ℝ) by
    rw [z,← exp_add,← half_log h0]; congr 1; ring] at hf
  linarith only [hL,hf,hb]

private lemma half_exp : exp (-(1/2)) ≤ 61/100 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have h : exp (1/2)^2 = exp 1 := by rw [← exp_nat_mul]; norm_num
  have hh := exp_pos (1/2)
  nlinarith [exp_one_gt_d9]

variable {m n : ℕ} [NeZero m] {h : ℝ → ℝ}
omit [NeZero m] in
theorem trivial_bound (χ : DirichletCharacter ℂ m) (hk : Kernel n h) :
    ‖∑' j : ℕ, laplaceTransform h (dirichletTrivialZero χ j)‖ ≤ 16/5 * log n := by
  have hl := Real.log_natCast_nonneg n
  have hdom : ∀ j : ℕ, ‖laplaceTransform h (dirichletTrivialZero χ j)‖ ≤
      (61/50 * log n) * (61/100)^j := by
    intro j
    have hre : (dirichletTrivialZero χ j).re ≤ -(2*(j:ℝ)) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re]
    refine (hk.neg (hre.trans (by simp))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    calc
      _ ≤ exp (-(1/2))^j := by rw [← exp_nat_mul,exp_le_exp]; linarith
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le half_exp _
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100)
    (by norm_num)).mul_left (61/50 * log n)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hg.summable
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hdom hg.summable).trans ?_)
  rw [hg.tsum_eq]
  linarith

def scale (m : ℕ) := max 1 (log (m:ℝ))

theorem critical_bound (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive)
    (hn : 442414 < n) (hk : Kernel n h) :
    ‖∑' s : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform h) s‖ ≤
      27/10 * √(n:ℝ) * scale m := by
  let A := 159/10 * √(n:ℝ)
  have hA : 0 ≤ A := by unfold A; positivity
  have hc : ∀ {s : ℂ}, s.re = 1/2 →
      ‖laplaceTransform h s‖ ≤ A / (Bval^2 + s.im^2) := by
    intro s hs
    rw [Bval_sq]
    exact (hk.crit hs).trans (div_le_div_of_nonneg_right (raw_critical_coeff hn) (by positivity))
  have hB := Bval_pos
  have hC : A/Bval/2 ≤ 27/10 * √(n:ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ hB]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right Bval_gt.le (Real.sqrt_nonneg (n:ℝ)),
      Real.sqrt_nonneg (n:ℝ)]
  have hsc : 1 ≤ scale m := le_max_left _ _
  have hn0 : 0 ≤ A / Bval := by positivity
  have hx : ‖∑' s : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform h) s‖ ≤
      A/Bval*(scale m/2) := by
    by_cases ht : χ = 1
    · have hm := eq_one_of_isPrimitive_eq_one hp ht
      subst m
      subst χ
      exact (Zeros.principal h hA hc).trans (mul_le_mul_of_nonneg_left (by linarith) hn0)
    · exact (Zeros.nonprincipal χ hp ht h hA hc).trans
        (mul_le_mul_of_nonneg_left (by linarith [show log m ≤ scale m from le_max_right _ _]) hn0)
  exact hx.trans (by rw [show A/Bval*(scale m/2) = A/Bval/2*scale m by ring]
                     exact mul_le_mul_of_nonneg_right hC (by linarith))

theorem primitive (χ : DirichletCharacter ℂ m) (hp : χ.IsPrimitive)
    (hn : 442414 < n) (hk : Kernel n h) :
    ‖rough n χ - (if m = 1 then (n:ℂ) else 0)‖ ≤
      31/10 * √(n:ℝ) * max 1 (log (m:ℝ)) := by
  have h0 : 0 < n := by omega
  have hf := mangoldtSum_eq_full_zero_sums_of_cubic hp hk.cont hk.supp
    (by linarith [log_cut hn]) hk.cubic (by norm_num)
  have h1 := deletion h0 χ
  have h2 := smoothing h0 χ h hk.sample hk.zero
  have h3 := trivial_bound χ hk
  have h4 := critical_bound χ hp hn hk
  have h5 : ‖(if m = 1 then laplaceTransform h 1 else 0) -
      (if m = 1 then (n:ℂ) else 0)‖ ≤ 2 := by
    split
    · exact hk.pole
    · norm_num
  let P := if m = 1 then laplaceTransform h 1 else 0
  let Q := if m = 1 then (n:ℂ) else 0
  let T := ∑' j, laplaceTransform h (dirichletTrivialZero χ j)
  let Z := ∑' s, dirichletCriticalZeroTerm χ (laplaceTransform h) s
  have he : rough n χ - Q =
      -(full n χ - rough n χ) - (mangoldtSum χ h - full n χ) + (P-Q) - T - Z := by
    change mangoldtSum χ h = P - T - Z at hf
    rw [hf]
    ring
  change ‖rough n χ - Q‖ ≤ 31/10 * √(n:ℝ) * scale m
  rw [he]
  calc
    _ ≤ 61/50*(z n * log n) + 1 + 2 + 16/5 * log n + 27/10 * √(n:ℝ) * scale m := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ h4)
      refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
      refine (norm_add_le _ _).trans (add_le_add ?_ h5)
      refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
      rwa [norm_neg]
    _ ≤ _ := by
      have hm : 1 ≤ scale m := le_max_left _ _
      linarith only [auxiliary_budget hn, mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg (n:ℝ))]

end Conjectures.Goldbach.GmxRoughFifthMass.Source
