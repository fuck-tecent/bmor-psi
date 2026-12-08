import Mathlib

namespace DMISG

/-! ### Region CORE -/

theorem core_B_bound {n : ℕ} (z : Fin n → ℂ) (T : Finset (Fin n)) (c : ℝ)
    (hc : ∑ j ∈ Tᶜ, ‖z j‖ ≤ c) (t : ℝ) (ht : 0 ≤ t) :
    ‖∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j) - 1‖ ≤ Real.exp (c * t) - 1 := by
  have h1 : ∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j) = ∏ j ∈ Tᶜ, (1 + (-((t : ℂ) * z j))) := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    ring
  rw [h1]
  refine (Finset.norm_prod_one_add_sub_one_le _ _).trans ?_
  have h2 : ∑ j ∈ Tᶜ, ‖-((t : ℂ) * z j)‖ = t * ∑ j ∈ Tᶜ, ‖z j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  rw [h2]
  have h3 : t * ∑ j ∈ Tᶜ, ‖z j‖ ≤ c * t := by
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left hc ht
  linarith [Real.exp_le_exp.mpr h3]

/-- Perturbation lower bound: splitting the product over the inner index set `T`
and its complement, the outer factors only perturb by `exp (c t) - 1`. -/
theorem core {n : ℕ} (z : Fin n → ℂ) (T : Finset (Fin n)) (c : ℝ)
    (hc : ∑ j ∈ Tᶜ, ‖z j‖ ≤ c) (g : ℝ → ℝ) (hg : Continuous g)
    (hgT : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖∏ j ∈ T, (1 - (t : ℂ) * z j)‖ ≤ g t) :
    ‖∫ t in (0 : ℝ)..1, ∏ j ∈ T, (1 - (t : ℂ) * z j)‖
        - ∫ t in (0 : ℝ)..1, g t * (Real.exp (c * t) - 1)
      ≤ ‖∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))‖ := by
  have hAc : Continuous (fun t : ℝ => ∏ j ∈ T, (1 - (t : ℂ) * z j)) := by fun_prop
  have hBc : Continuous (fun t : ℝ => ∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j)) := by fun_prop
  have hEc : Continuous (fun t : ℝ =>
      (∏ j ∈ T, (1 - (t : ℂ) * z j)) * ((∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j)) - 1)) :=
    hAc.mul (hBc.sub continuous_const)
  have hsplit : (fun t : ℝ => Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j)))
      = fun t : ℝ => (∏ j ∈ T, (1 - (t : ℂ) * z j))
          + (∏ j ∈ T, (1 - (t : ℂ) * z j)) * ((∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j)) - 1) := by
    funext t
    rw [← Finset.prod_mul_prod_compl T]
    ring
  rw [hsplit, intervalIntegral.integral_add (hAc.intervalIntegrable _ _)
    (hEc.intervalIntegrable _ _)]
  have hE : ‖∫ t in (0 : ℝ)..1,
      (∏ j ∈ T, (1 - (t : ℂ) * z j)) * ((∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j)) - 1)‖
        ≤ ∫ t in (0 : ℝ)..1, g t * (Real.exp (c * t) - 1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
    · exact hEc.norm.intervalIntegrable _ _
    · exact (hg.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const)).intervalIntegrable _ _
    · intro t ht
      rw [norm_mul]
      have h1 := hgT t ht
      have h2 := core_B_bound z T c hc t ht.1
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  set X := ∫ t in (0 : ℝ)..1, ∏ j ∈ T, (1 - (t : ℂ) * z j)
  set Y := ∫ t in (0 : ℝ)..1,
      (∏ j ∈ T, (1 - (t : ℂ) * z j)) * ((∏ j ∈ Tᶜ, (1 - (t : ℂ) * z j)) - 1)
  have hXY := norm_add_le (X + Y) (-Y)
  rw [add_neg_cancel_right, norm_neg] at hXY
  linarith

/-! ### Region CALC1 -/

theorem c1_exp_bound : Real.exp (5 / 3) < 16 / 3 := by
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h3 : Real.exp (5 / 3) ^ 3 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  by_contra hn
  have h := not_lt.mp hn
  have h4 : (16 / 3 : ℝ) ^ 3 ≤ Real.exp (5 / 3) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) h 3
  have h5 : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ h1 h0.le (by norm_num)
  rw [h3] at h4
  norm_num at h4 h5
  linarith

theorem c1_err : ∫ t in (0 : ℝ)..1, (1 - t) * (Real.exp (5 / 3 * t) - 1) < 23 / 50 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => ((1 - t) * (5 / 3) + 1) * Real.exp (5 / 3 * t) / (5 / 3) ^ 2
        - t + t ^ 2 / 2) ((1 - x) * (Real.exp (5 / 3 * x) - 1)) x := by
    intro x _
    have e1 : HasDerivAt (fun t : ℝ => 5 / 3 * t) (5 / 3) x := by
      simpa using (hasDerivAt_id x).const_mul (5 / 3 : ℝ)
    have e2 := e1.exp
    have l1 : HasDerivAt (fun t : ℝ => (1 - t) * (5 / 3) + 1) (-(5 / 3)) x := by
      have := ((hasDerivAt_id x).const_sub 1).mul_const (5 / 3 : ℝ)
      simpa using this.add_const 1
    have p := ((l1.mul e2).div_const ((5 / 3 : ℝ) ^ 2)).sub (hasDerivAt_id x)
    have q := p.add ((hasDerivAt_pow 2 x).div_const 2)
    convert q using 1
    · ext t; simp
    · simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · have := c1_exp_bound
    norm_num
    nlinarith
  · apply Continuous.intervalIntegrable
    fun_prop

theorem c1_main : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) = 1 / 2 := by
  have h : (fun t : ℝ => (1 - (t : ℂ))) = fun t : ℝ => (((1 - t : ℝ)) : ℂ) := by
    ext t; push_cast; ring
  rw [h, intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_sub, integral_id, intervalIntegral.integral_const]
  · norm_num
  · exact intervalIntegrable_const
  · exact intervalIntegral.intervalIntegrable_id

/-! ### Region CALC2 -/

theorem c2_err : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * (Real.exp (4 / 5 * t) - 1) ≤ 29 / 100 := by
  have hle : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * (Real.exp (4 / 5 * t) - 1)
      ≤ ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * (4 / 5 * t + (4 / 5 * t) ^ 2) := by
    apply intervalIntegral.integral_mono_on zero_le_one
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - t ^ 2) * (Real.exp (4 / 5 * t) - 1)).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - t ^ 2) * (4 / 5 * t + (4 / 5 * t) ^ 2)).intervalIntegrable 0 1
    · intro t ht
      obtain ⟨h0, h1⟩ := ht
      have hx : |4 / 5 * t| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
      have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith
      apply mul_le_mul_of_nonneg_left _ hnn
      linarith
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * (4 / 5 * t + (4 / 5 * t) ^ 2) = 107 / 375 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => 2 / 5 * t ^ 2 + 16 / 75 * t ^ 3 - 1 / 5 * t ^ 4 - 16 / 125 * t ^ 5)]
    · norm_num
    · intro x _
      have := ((((hasDerivAt_pow 2 x).const_mul (2 / 5 : ℝ)).add
        ((hasDerivAt_pow 3 x).const_mul (16 / 75 : ℝ))).sub
        ((hasDerivAt_pow 4 x).const_mul (1 / 5 : ℝ))).sub
        ((hasDerivAt_pow 5 x).const_mul (16 / 125 : ℝ))
      convert this using 1
      push_cast
      ring
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - t ^ 2) * (4 / 5 * t + (4 / 5 * t) ^ 2)).intervalIntegrable 0 1
  linarith

theorem c2_main (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 / 3 ≤ ‖∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * w)‖ := by
  have hI : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * w) = 1 / 2 - w / 6 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => (((t - t ^ 2 / 2 : ℝ)) : ℂ) + w * (((t ^ 3 / 3 - t ^ 2 / 2 : ℝ)) : ℂ))]
    · push_cast
      ring
    · intro x _
      have h1 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - x) x := by
        have := (hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert this using 1
        norm_num
      have h2 : HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2) (x ^ 2 - x) x := by
        have := ((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)
        convert this using 1
        push_cast
        ring
      have := h1.ofReal_comp.add (h2.ofReal_comp.const_mul w)
      convert this using 1
      push_cast
      ring
    · exact (by fun_prop : Continuous fun t : ℝ =>
        (1 - (t : ℂ)) * (1 - (t : ℂ) * w)).intervalIntegrable 0 1
  rw [hI]
  have h6 : ‖w / 6‖ = ‖w‖ / 6 := by
    rw [norm_div]; norm_num
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have := norm_sub_norm_le (1 / 2 : ℂ) (w / 6)
  rw [h6, h2] at this
  linarith

/-! ### Region PART1 -/

theorem p1_main {d : ℕ} (hd : 25 ≤ d) (ζ : Fin (d - 1) → ℂ) (j₀ : Fin (d - 1))
    (hne : ∀ j : Fin (d - 1), ζ j ≠ 0)
    (hsep : ∀ j : Fin (d - 1), j ≠ j₀ → ((3 : ℝ) / 5 * (d : ℝ)) * ‖ζ j₀‖ ≤ ‖ζ j‖) :
    (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
      Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j₀ / ζ j)))‖ := by
  have hd1 : 1 ≤ d := by omega
  have hcast : ((d - 1 + 1 : ℕ) : ℂ) = (d : ℂ) := by rw [Nat.sub_add_cancel hd1]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd25 : (25 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : ∀ j ∈ ({j₀} : Finset (Fin (d - 1)))ᶜ, ‖ζ j₀ / ζ j‖ ≤ 5 / (3 * d) := by
    intro j hj
    have hj' : j ≠ j₀ := by simpa using hj
    have hpos : 0 < ‖ζ j‖ := norm_pos_iff.mpr (hne j)
    rw [norm_div, div_le_div_iff₀ hpos (by positivity)]
    have := hsep j hj'
    nlinarith [norm_nonneg (ζ j₀)]
  have hc : ∑ j ∈ ({j₀} : Finset (Fin (d - 1)))ᶜ, ‖ζ j₀ / ζ j‖ ≤ 5 / 3 := by
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    have hcard : (({j₀} : Finset (Fin (d - 1)))ᶜ.card : ℝ) ≤ d := by
      have h1 : ({j₀} : Finset (Fin (d - 1)))ᶜ.card ≤ d := by
        refine (Finset.card_le_univ _).trans ?_
        simp
      exact_mod_cast h1
    rw [nsmul_eq_mul]
    calc (({j₀} : Finset (Fin (d - 1)))ᶜ.card : ℝ) * (5 / (3 * d))
        ≤ d * (5 / (3 * d)) := by gcongr
      _ = 5 / 3 := by field_simp
  have hgT : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∏ j ∈ ({j₀} : Finset (Fin (d - 1))), (1 - (t : ℂ) * (ζ j₀ / ζ j))‖ ≤ 1 - t := by
    intro t ht
    rw [Finset.prod_singleton, div_self (hne j₀), mul_one,
      show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
  have h := core (fun j => ζ j₀ / ζ j) {j₀} (5 / 3) hc (fun t => 1 - t) (by continuity) hgT
  have hI : (∫ t in (0 : ℝ)..1, ∏ j ∈ ({j₀} : Finset (Fin (d - 1))), (1 - (t : ℂ) * (ζ j₀ / ζ j)))
      = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Finset.prod_singleton, div_self (hne j₀), mul_one]
  rw [hI, c1_main] at h
  have herr := c1_err
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [norm_div, norm_one]
    simp
  rw [hhalf] at h
  rw [hcast, norm_mul, Complex.norm_natCast]
  set N := ‖∫ t in (0 : ℝ)..1,
      Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j₀ / ζ j)))‖ with hN
  have hN1 : 1 / 25 < N := by linarith
  nlinarith

/-! ### Region PART2 -/

theorem p2_ordered {d : ℕ} (hd : 33 ≤ d) (ζ : Fin (d - 1) → ℂ) (x y : Fin (d - 1))
    (hxy : x ≠ y) (r_min : ℝ) (hne : ∀ j : Fin (d - 1), ζ j ≠ 0) (_hr : 0 < r_min)
    (hle : ‖ζ x‖ ≤ ‖ζ y‖) (hinx : ‖ζ x‖ ≤ ((3 : ℝ) / 2) * r_min)
    (hout : ∀ j : Fin (d - 1), j ∉ ({x, y} : Finset (Fin (d - 1))) →
      ((5 : ℝ) / 4 * (d : ℝ)) * (((3 : ℝ) / 2) * r_min) ≤ ‖ζ j‖) :
    (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
      Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ x / ζ j)))‖ := by
  have hd1 : 1 ≤ d := by omega
  have hcast : ((d - 1 + 1 : ℕ) : ℂ) = (d : ℂ) := by rw [Nat.sub_add_cancel hd1]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd33 : (33 : ℝ) ≤ d := by exact_mod_cast hd
  set w : ℂ := ζ x / ζ y with hwdef
  have hw : ‖w‖ ≤ 1 := by
    rw [hwdef, norm_div]
    exact div_le_one_of_le₀ hle (norm_nonneg _)
  have hb : ∀ j ∈ ({x, y} : Finset (Fin (d - 1)))ᶜ, ‖ζ x / ζ j‖ ≤ 4 / (5 * d) := by
    intro j hj
    have hj' : j ∉ ({x, y} : Finset (Fin (d - 1))) := Finset.mem_compl.mp hj
    have hpos : 0 < ‖ζ j‖ := norm_pos_iff.mpr (hne j)
    rw [norm_div, div_le_div_iff₀ hpos (by positivity)]
    have := hout j hj'
    nlinarith [norm_nonneg (ζ x)]
  have hc : ∑ j ∈ ({x, y} : Finset (Fin (d - 1)))ᶜ, ‖ζ x / ζ j‖ ≤ 4 / 5 := by
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    have hcard : (({x, y} : Finset (Fin (d - 1)))ᶜ.card : ℝ) ≤ d := by
      have h1 : ({x, y} : Finset (Fin (d - 1)))ᶜ.card ≤ d := by
        refine (Finset.card_le_univ _).trans ?_
        simp
      exact_mod_cast h1
    rw [nsmul_eq_mul]
    calc (({x, y} : Finset (Fin (d - 1)))ᶜ.card : ℝ) * (4 / (5 * d))
        ≤ d * (4 / (5 * d)) := by gcongr
      _ = 4 / 5 := by field_simp
  have hgT : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∏ j ∈ ({x, y} : Finset (Fin (d - 1))), (1 - (t : ℂ) * (ζ x / ζ j))‖ ≤ 1 - t ^ 2 := by
    intro t ht
    rw [Finset.prod_pair hxy, div_self (hne x), mul_one, ← hwdef, norm_mul,
      show (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
    have h2 : ‖1 - (t : ℂ) * w‖ ≤ 1 + t := by
      calc ‖1 - (t : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) * w‖ := norm_sub_le _ _
        _ = 1 + t * ‖w‖ := by
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        _ ≤ 1 + t := by nlinarith [ht.1]
    calc (1 - t) * ‖1 - (t : ℂ) * w‖ ≤ (1 - t) * (1 + t) :=
          mul_le_mul_of_nonneg_left h2 (by linarith [ht.2])
      _ = 1 - t ^ 2 := by ring
  have h := core (fun j => ζ x / ζ j) {x, y} (4 / 5) hc (fun t => 1 - t ^ 2)
    (by continuity) hgT
  have hI : (∫ t in (0 : ℝ)..1, ∏ j ∈ ({x, y} : Finset (Fin (d - 1))), (1 - (t : ℂ) * (ζ x / ζ j)))
      = ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * w) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Finset.prod_pair hxy, div_self (hne x), mul_one, hwdef]
  rw [hI] at h
  have hmain := c2_main w hw
  have herr := c2_err
  rw [hcast, norm_mul, Complex.norm_natCast]
  set N := ‖∫ t in (0 : ℝ)..1,
      Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ x / ζ j)))‖ with hN
  have hN1 : 13 / 300 ≤ N := by linarith
  nlinarith

theorem p2_main {d : ℕ} (hd : 33 ≤ d) (ζ : Fin (d - 1) → ℂ) (S_in : Finset (Fin (d - 1)))
    (r_min : ℝ) (hne : ∀ j : Fin (d - 1), ζ j ≠ 0) (hcard : S_in.card = 2) (hr : 0 < r_min)
    (hin : ∀ i ∈ S_in, r_min ≤ ‖ζ i‖ ∧ ‖ζ i‖ ≤ ((3 : ℝ) / 2) * r_min)
    (hout : ∀ j : Fin (d - 1), j ∉ S_in →
      ((5 : ℝ) / 4 * (d : ℝ)) * (((3 : ℝ) / 2) * r_min) ≤ ‖ζ j‖) :
    ∃ k : Fin (d - 1), (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
      Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ k / ζ j)))‖ := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  rcases le_total ‖ζ x‖ ‖ζ y‖ with h | h
  · exact ⟨x, p2_ordered hd ζ x y hxy r_min hne hr h
      (hin x (Finset.mem_insert_self _ _)).2 hout⟩
  · refine ⟨y, p2_ordered hd ζ y x hxy.symm r_min hne hr h
      (hin y (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2 ?_⟩
    rw [Finset.pair_comm]
    exact hout

/-! ### Region MAIN -/

theorem main : ((∀ {d : ℕ}, 25 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ) (j₀ : Fin (d - 1)), (∀ j : Fin (d - 1), ζ j ≠ 0) → (∀ j : Fin (d - 1), j ≠ j₀ → ((3 : ℝ) / 5 * (d : ℝ)) * ‖ζ j₀‖ ≤ ‖ζ j‖) → ∃ k : Fin (d - 1), (1 : ℝ) < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ {d : ℕ}, 33 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ) (S_in : Finset (Fin (d - 1))) (r_min : ℝ), (∀ j : Fin (d - 1), ζ j ≠ 0) → S_in.card = 2 → 0 < r_min → (∀ i ∈ S_in, r_min ≤ ‖ζ i‖ ∧ ‖ζ i‖ ≤ ((3 : ℝ) / 2) * r_min) → (∀ j : Fin (d - 1), j ∉ S_in → ((5 : ℝ) / 4 * (d : ℝ)) * (((3 : ℝ) / 2) * r_min) ≤ ‖ζ j‖) → ∃ k : Fin (d - 1), (1 : ℝ) < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖)) := by
  refine ⟨fun hd ζ j₀ hne hsep => ⟨j₀, p1_main hd ζ j₀ hne hsep⟩, ?_⟩
  intro d hd ζ S_in r_min hne hcard hr hin hout
  exact p2_main hd ζ S_in r_min hne hcard hr hin hout

end DMISG

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.DualsmaleMulticlusterInnerScaleGap : ((∀ {d : ℕ}, 25 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ) (j₀ : Fin (d - 1)), (∀ j : Fin (d - 1), ζ j ≠ 0) → (∀ j : Fin (d - 1), j ≠ j₀ → ((3 : ℝ) / 5 * (d : ℝ)) * ‖ζ j₀‖ ≤ ‖ζ j‖) → ∃ k : Fin (d - 1), (1 : ℝ) < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖) ∧ (∀ {d : ℕ}, 33 ≤ d → ∀ (ζ : Fin (d - 1) → ℂ) (S_in : Finset (Fin (d - 1))) (r_min : ℝ), (∀ j : Fin (d - 1), ζ j ≠ 0) → S_in.card = 2 → 0 < r_min → (∀ i ∈ S_in, r_min ≤ ‖ζ i‖ ∧ ‖ζ i‖ ≤ ((3 : ℝ) / 2) * r_min) → (∀ j : Fin (d - 1), j ∉ S_in → ((5 : ℝ) / 4 * (d : ℝ)) * (((3 : ℝ) / 2) * r_min) ≤ ‖ζ j‖) → ∃ k : Fin (d - 1), (1 : ℝ) < ‖(fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))) (d - 1) (fun j => ζ k / ζ j)‖)) := by
  exact DMISG.main
