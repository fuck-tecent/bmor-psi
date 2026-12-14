import Mathlib

private lemma q4_upper_bound_of_second_deriv
    (f : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hf : ContDiff ℝ 2 f)
    (hM2 : ∀ x ∈ Set.Icc a b, -M ≤ iteratedDeriv 2 f x) :
    ∀ t ∈ Set.Icc a b,
      f t ≤ max (f a) (f b) + (M / 2) * (t - a) * (b - t) := by
  intro t ht
  let p : ℝ → ℝ := fun x => (M / 2) * ((x - a) * (x - b))
  let g : ℝ → ℝ := fun x => f x + p x
  have hp_hasDeriv : ∀ x : ℝ, HasDerivAt p (M * x - (M / 2) * (a + b)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun y : ℝ => y - b) 1 x := (hasDerivAt_id x).sub_const b
    have h3 : HasDerivAt (fun y : ℝ => (y - a) * (y - b)) (1 * (x - b) + (x - a) * 1) x :=
      h1.mul h2
    have h4 : HasDerivAt p ((M / 2) * (1 * (x - b) + (x - a) * 1)) x :=
      h3.const_mul (M / 2)
    convert h4 using 1
    ring
  have hp_deriv : deriv p = fun x => M * x - (M / 2) * (a + b) := by
    ext x
    exact (hp_hasDeriv x).deriv
  have hp'_hasDeriv : ∀ x : ℝ, HasDerivAt (deriv p) M x := by
    intro x
    rw [hp_deriv]
    have h1 : HasDerivAt (fun y : ℝ => M * y - (M / 2) * (a + b)) (M * 1) x :=
      ((hasDerivAt_id x).const_mul M).sub_const ((M / 2) * (a + b))
    convert h1 using 1
    ring
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have h1 : Differentiable ℝ (iteratedDeriv 1 f) :=
      hf.differentiable_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using h1
  have hp_diff : Differentiable ℝ p := fun x => (hp_hasDeriv x).differentiableAt
  have hp'_diff : Differentiable ℝ (deriv p) := fun x => (hp'_hasDeriv x).differentiableAt
  have hg_deriv : deriv g = fun x => deriv f x + deriv p x := by
    ext x
    exact deriv_add (hf_diff x) (hp_diff x)
  have hg_convex : ConvexOn ℝ (Set.Icc a b) g := by
    apply convexOn_of_deriv2_nonneg (convex_Icc a b)
    · exact (hf_diff.continuous.add hp_diff.continuous).continuousOn
    · exact (hf_diff.add hp_diff).differentiableOn
    · rw [hg_deriv]
      exact (hf'_diff.add hp'_diff).differentiableOn
    · intro x hx
      have hxIcc : x ∈ Set.Icc a b := interior_subset hx
      change 0 ≤ deriv (deriv g) x
      rw [hg_deriv]
      have hd : deriv (fun y => deriv f y + deriv p y) x =
          deriv (deriv f) x + deriv (deriv p) x :=
        deriv_add (hf'_diff x) (hp'_diff x)
      rw [hd, (hp'_hasDeriv x).deriv]
      have h2 : deriv (deriv f) x = iteratedDeriv 2 f x := by
        rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]
      linarith [hM2 x hxIcc]
  have hba : 0 < b - a := sub_pos.mpr hab
  have hw1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
  have hw2 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hw_sum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by
    field_simp [hba.ne']
    ring
  have hcomb : ((b - t) / (b - a)) • a + ((t - a) / (b - a)) • b = t := by
    simp only [smul_eq_mul]
    field_simp [hba.ne']
    ring
  have hconv := hg_convex.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
    hw1 hw2 hw_sum
  rw [hcomb] at hconv
  have hga : g a = f a := by simp only [g, p, sub_self, zero_mul, mul_zero, add_zero]
  have hgb : g b = f b := by simp only [g, p, sub_self, mul_zero, add_zero]
  rw [hga, hgb] at hconv
  simp only [smul_eq_mul] at hconv
  have hmax : ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b ≤ max (f a) (f b) := by
    calc
      ((b - t) / (b - a)) * f a + ((t - a) / (b - a)) * f b
          ≤ ((b - t) / (b - a)) * max (f a) (f b) +
            ((t - a) / (b - a)) * max (f a) (f b) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
      _ = ((b - t) / (b - a) + (t - a) / (b - a)) * max (f a) (f b) := by ring
      _ = max (f a) (f b) := by rw [hw_sum, one_mul]
  have hgt : g t ≤ max (f a) (f b) := hconv.trans hmax
  have hgt' : f t + (M / 2) * ((t - a) * (t - b)) ≤ max (f a) (f b) := hgt
  linarith

theorem Conjectures.Tfc.Q4AngularGridInterpolation : (by
  classical
  exact
    let θ : ℕ → ℝ := fun i => (i : ℝ)*Real.pi/384
    ∀ (f : ℝ → ℝ) (q : ℕ → ℝ) (ε M : ℝ),
      ContDiff ℝ 2 f → 0 ≤ M →
      (∀ i ≤ 384, |f (θ i)-q i| ≤ ε) →
      (∀ t ∈ Set.Icc (0 : ℝ) Real.pi, |iteratedDeriv 2 f t| ≤ M) →
      ∀ j < 384, ∀ t ∈ Set.Icc (θ j) (θ (j+1)),
        |f t| ≤ max (|q j|) (|q (j+1)|) + ε + (22/(7*384))^2*M/8) := by
  dsimp only
  intro f q ε M hf hM hq hM2 j hj t ht
  let θ : ℕ → ℝ := fun i => (i : ℝ) * Real.pi / 384
  let a : ℝ := θ j
  let b : ℝ := θ (j + 1)
  have hba_eq : b - a = Real.pi / 384 := by
    dsimp only [a, b, θ]
    push_cast
    ring
  have hba : 0 < b - a := by
    rw [hba_eq]
    exact div_pos Real.pi_pos (by norm_num)
  have hab : a < b := sub_pos.mp hba
  have ha0 : 0 ≤ a := by
    dsimp only [a, θ]
    positivity
  have hb_pi : b ≤ Real.pi := by
    dsimp only [b, θ]
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ 384 := by exact_mod_cast Nat.succ_le_of_lt hj
    nlinarith [Real.pi_pos]
  have hsub : ∀ x ∈ Set.Icc a b, x ∈ Set.Icc (0 : ℝ) Real.pi := fun x hx =>
    ⟨ha0.trans hx.1, hx.2.trans hb_pi⟩
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'_diff : Differentiable ℝ (deriv f) := by
    have h1 : Differentiable ℝ (iteratedDeriv 1 f) :=
      hf.differentiable_iteratedDeriv 1 (by norm_num)
    simpa only [iteratedDeriv_one] using h1
  have hneg2 : ∀ x : ℝ, iteratedDeriv 2 (fun y => -f y) x = -iteratedDeriv 2 f x := by
    intro x
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv (fun y => -f y) = fun y => -deriv f y := by
      ext y
      exact (hf_diff y).hasDerivAt.neg.deriv
    rw [h1]
    exact (hf'_diff x).hasDerivAt.neg.deriv
  have hpos := q4_upper_bound_of_second_deriv f a b M hab hf
    (fun x hx => (abs_le.mp (hM2 x (hsub x hx))).1) t ht
  have hneg := q4_upper_bound_of_second_deriv (fun y => -f y) a b M hab hf.neg
    (fun x hx => by
      rw [hneg2 x]
      linarith [(abs_le.mp (hM2 x (hsub x hx))).2]) t ht
  have hqj : |f a - q j| ≤ ε := hq j (Nat.le_of_lt hj)
  have hqj1 : |f b - q (j + 1)| ≤ ε := hq (j + 1) (Nat.succ_le_of_lt hj)
  have hfa_le : f a ≤ |q j| + ε := by
    linarith [(abs_le.mp hqj).2, le_abs_self (q j)]
  have hfb_le : f b ≤ |q (j + 1)| + ε := by
    linarith [(abs_le.mp hqj1).2, le_abs_self (q (j + 1))]
  have hfa_neg_le : -f a ≤ |q j| + ε := by
    linarith [(abs_le.mp hqj).1, neg_le_abs (q j)]
  have hfb_neg_le : -f b ≤ |q (j + 1)| + ε := by
    linarith [(abs_le.mp hqj1).1, neg_le_abs (q (j + 1))]
  have hmax_pos : max (f a) (f b) ≤ max (|q j|) (|q (j + 1)|) + ε :=
    max_le (hfa_le.trans (by linarith [le_max_left (|q j|) (|q (j + 1)|)]))
      (hfb_le.trans (by linarith [le_max_right (|q j|) (|q (j + 1)|)]))
  have hmax_neg : max (-f a) (-f b) ≤ max (|q j|) (|q (j + 1)|) + ε :=
    max_le (hfa_neg_le.trans (by linarith [le_max_left (|q j|) (|q (j + 1)|)]))
      (hfb_neg_le.trans (by linarith [le_max_right (|q j|) (|q (j + 1)|)]))
  have hprod : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (t - (a + b) / 2)]
  have hpi : Real.pi ≤ 22 / 7 := by
    linarith [Real.pi_lt_d4]
  have hba_le : b - a ≤ 22 / (7 * 384) := by
    rw [hba_eq]
    linarith
  have hba_sq : (b - a) ^ 2 ≤ (22 / (7 * 384)) ^ 2 := by
    nlinarith [hba.le, hba_le]
  have hrem : (M / 2) * (t - a) * (b - t) ≤ (22 / (7 * 384)) ^ 2 * M / 8 := by
    nlinarith [hM, hprod, hba_sq]
  apply abs_le.mpr
  constructor <;> linarith
