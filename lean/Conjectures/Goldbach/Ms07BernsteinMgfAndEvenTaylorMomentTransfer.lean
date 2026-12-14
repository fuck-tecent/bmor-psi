import Mathlib

theorem Conjectures.Goldbach.Ms07BernsteinMgfAndEvenTaylorMomentTransfer : (letI := Classical.propDecidable;
(∀ (m : ℕ) (prob Z : Fin m → ℝ) (B0 s : ℝ),
  0 < B0 → 0 ≤ s → s * B0 < 3 →
  (∀ i : Fin m, 0 ≤ prob i ∧ |Z i| ≤ B0) →
  (Finset.univ : Finset (Fin m)).sum prob = 1 →
  (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Z i) = 0 →
  let v : ℝ := (Finset.univ : Finset (Fin m)).sum (fun i => prob i * ((Z i) ^ 2))
  (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Real.exp (s * Z i)) ≤
    Real.exp ((s ^ 2 * v) / (2 * (1 - s * B0 / 3)))) ∧
(∀ (u : ℝ) (r : ℕ),
  ‖Complex.exp ((u : ℂ) * Complex.I) -
    (Finset.range (2 * r)).sum
      (fun a => (((u : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ))‖ ≤
    (|u| ^ (2 * r)) / (Nat.factorial (2 * r) : ℝ)) ∧
(∀ (m1 m2 r : ℕ) (p1 S1 : Fin m1 → ℝ) (p2 S2 : Fin m2 → ℝ) (eps_mom : ℝ),
  1 ≤ r → 0 ≤ eps_mom →
  (∀ i : Fin m1, 0 ≤ p1 i) → (Finset.univ : Finset (Fin m1)).sum p1 = 1 →
  (∀ j : Fin m2, 0 ≤ p2 j) → (Finset.univ : Finset (Fin m2)).sum p2 = 1 →
  (∀ a : ℕ, 1 ≤ a → a ≤ 2 * r →
    |((Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * ((S1 i) ^ a))) -
     ((Finset.univ : Finset (Fin m2)).sum (fun j => p2 j * ((S2 j) ^ a)))| ≤ eps_mom) →
  ‖((Finset.univ : Finset (Fin m1)).sum
      (fun i => ((p1 i : ℝ) : ℂ) * Complex.exp ((S1 i : ℂ) * Complex.I))) -
   ((Finset.univ : Finset (Fin m2)).sum
      (fun j => ((p2 j : ℝ) : ℂ) * Complex.exp ((S2 j : ℂ) * Complex.I)))‖ ≤
    Real.exp 1 * eps_mom +
      2 * ((Finset.univ : Finset (Fin m2)).sum (fun j => p2 j * ((S2 j) ^ (2 * r)))) /
        (Nat.factorial (2 * r) : ℝ))) := by
  have L : ∀ c : ℂ, c.re = 0 → ‖c‖ = 1 → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖Complex.exp ((x : ℂ) * c) - (Finset.range n).sum (fun a => ((x : ℂ) * c) ^ a / (Nat.factorial a : ℂ))‖
        ≤ x ^ n / (Nat.factorial n : ℝ) := by
    intro c hre hc n
    induction n with
    | zero =>
      intro x hx
      simp [Complex.norm_exp, hre]
    | succ n ih =>
      intro u hu
      have hderiv : ∀ y : ℝ, HasDerivAt
          (fun y : ℝ => Complex.exp ((y : ℂ) * c) - (Finset.range (n + 1)).sum (fun a => ((y : ℂ) * c) ^ a / (Nat.factorial a : ℂ)))
          (c * (Complex.exp ((y : ℂ) * c) - (Finset.range n).sum (fun a => ((y : ℂ) * c) ^ a / (Nat.factorial a : ℂ)))) y := by
        intro y
        have h1 : HasDerivAt (fun y : ℝ => ((y : ℂ) * c)) c y := by
          simpa using ((hasDerivAt_id y).ofReal_comp.mul_const c)
        have h2 := h1.cexp
        have h3 : HasDerivAt (fun y : ℝ => (Finset.range (n + 1)).sum (fun a => ((y : ℂ) * c) ^ a / (Nat.factorial a : ℂ)))
            ((Finset.range (n + 1)).sum (fun a => ((a : ℂ) * ((y : ℂ) * c) ^ (a - 1) * c) / (Nat.factorial a : ℂ))) y := by
          apply HasDerivAt.fun_sum
          intro a _
          exact (h1.pow a).div_const _
        convert h2.sub h3 using 1
        rw [Finset.sum_range_succ', mul_sub, Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        congr 1
        · ring
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Nat.factorial_succ]
          push_cast
          have : (Nat.factorial a : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
          field_simp
      have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (y ^ n / (Nat.factorial n : ℝ)) y := by
        intro y
        convert (hasDerivAt_pow (n + 1) y).div_const ((Nat.factorial (n + 1) : ℝ)) using 1
        rw [Nat.factorial_succ]
        push_cast
        have : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        field_simp
      have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
        (f := fun y : ℝ => Complex.exp ((y : ℂ) * c) - (Finset.range (n + 1)).sum (fun a => ((y : ℂ) * c) ^ a / (Nat.factorial a : ℂ)))
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).hasDerivWithinAt) (B := fun y : ℝ => y ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
        (by simp [Finset.sum_range_succ']) hB
        (by
          intro y hy
          rw [norm_mul, hc, one_mul]
          exact ih y hy.1)
      exact key ⟨hu, le_refl u⟩
  have fac : ∀ n : ℕ, 2 * 3 ^ n ≤ Nat.factorial (n + 2) := by
    intro n
    induction n with
    | zero => simp [Nat.factorial]
    | succ n ih =>
      rw [Nat.factorial_succ, pow_succ]
      nlinarith
  have bern : ∀ x c : ℝ, |x| ≤ c → c < 3 →
      Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - c / 3)) := by
    intro x c hxc hc3
    have hc0 : 0 ≤ c := (abs_nonneg x).trans hxc
    have hs : HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    have hs2 := (hasSum_nat_add_iff' 2).mpr hs
    have hg : HasSum (fun n : ℕ => x ^ 2 / 2 * (c / 3) ^ n) (x ^ 2 / 2 * (1 - c / 3)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
    have hle := hasSum_le (fun n => ?_) hs2 hg
    · simp [Finset.sum_range_succ] at hle
      have hpos : 0 < 1 - c / 3 := by linarith
      have : x ^ 2 / 2 * (1 - c / 3)⁻¹ = x ^ 2 / (2 * (1 - c / 3)) := by
        field_simp
      linarith
    · have hf : (0 : ℝ) < (Nat.factorial (n + 2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hf2 : (2 * 3 ^ n : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by exact_mod_cast fac n
      have h1 : x ^ (n + 2) ≤ x ^ 2 * c ^ n := by
        calc x ^ (n + 2) ≤ |x ^ (n + 2)| := le_abs_self _
          _ = x ^ 2 * |x| ^ n := by rw [abs_pow, pow_add, mul_comm, ← abs_pow, abs_sq]
          _ ≤ x ^ 2 * c ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxc n) (sq_nonneg x)
      rw [div_le_iff₀ hf, div_pow]
      have h3 : (0 : ℝ) < 3 ^ n := by positivity
      have hcn : 0 ≤ c ^ n := by positivity
      calc x ^ (n + 2) ≤ x ^ 2 * c ^ n := h1
        _ = x ^ 2 / 2 * (c ^ n / 3 ^ n) * (2 * 3 ^ n) := by field_simp
        _ ≤ x ^ 2 / 2 * (c ^ n / 3 ^ n) * (Nat.factorial (n + 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hf2 (by positivity)
  have T : ∀ (u : ℝ) (n : ℕ), ‖Complex.exp ((u : ℂ) * Complex.I) -
      (Finset.range n).sum (fun a => (((u : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ))‖ ≤
      (|u| ^ n) / (Nat.factorial n : ℝ) := by
    intro u n
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      exact L Complex.I (by simp) (by simp) n u hu
    · have h := L (-Complex.I) (by simp) (by simp) n (-u) (by linarith)
      rw [abs_of_neg hu]
      have e : ((-u : ℝ) : ℂ) * (-Complex.I) = (u : ℂ) * Complex.I := by push_cast; ring
      rw [e] at h
      exact h
  refine ⟨?_, fun u r => T u (2 * r), ?_⟩
  · intro m prob Z B0 s hB0 hs hsB hpZ hsum hmean v
    have hD : 0 < 1 - s * B0 / 3 := by linarith
    have step : ∀ i, prob i * Real.exp (s * Z i) ≤ prob i * (1 + s * Z i + (s * Z i) ^ 2 / (2 * (1 - s * B0 / 3))) := by
      intro i
      refine mul_le_mul_of_nonneg_left (bern _ _ ?_ (by linarith)) (hpZ i).1
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hpZ i).2 hs
    refine (Finset.sum_le_sum (fun i _ => step i)).trans ?_
    have e : (Finset.univ : Finset (Fin m)).sum (fun i => prob i * (1 + s * Z i + (s * Z i) ^ 2 / (2 * (1 - s * B0 / 3)))) =
        (Finset.univ : Finset (Fin m)).sum prob + s * (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Z i) +
          (s ^ 2 * v) / (2 * (1 - s * B0 / 3)) := by
      simp only [v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e, hsum, hmean, mul_zero, add_zero, add_comm]
    exact Real.add_one_le_exp _
  intro m1 m2 r p1 S1 p2 S2 eps_mom hr heps hp1 hs1 hp2 hs2 hmom
  have split : ∀ (m : ℕ) (p S : Fin m → ℝ),
      (Finset.univ : Finset (Fin m)).sum (fun i => ((p i : ℝ) : ℂ) * Complex.exp ((S i : ℂ) * Complex.I)) =
      (Finset.range (2 * r)).sum (fun a => (Complex.I ^ a / (Nat.factorial a : ℂ)) *
          (((Finset.univ : Finset (Fin m)).sum (fun i => p i * (S i) ^ a) : ℝ) : ℂ)) +
      (Finset.univ : Finset (Fin m)).sum (fun i => ((p i : ℝ) : ℂ) * (Complex.exp ((S i : ℂ) * Complex.I) -
          (Finset.range (2 * r)).sum (fun a => (((S i : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ)))) := by
    intro m p S
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
    rw [Finset.sum_comm (s := Finset.range (2 * r))]
    have : ∀ i : Fin m, ∀ a : ℕ, Complex.I ^ a / (Nat.factorial a : ℂ) * ((p i : ℂ) * (S i : ℂ) ^ a) =
        (p i : ℂ) * (((S i : ℂ) * Complex.I) ^ a / (Nat.factorial a : ℂ)) := by
      intro i a
      rw [mul_pow]
      ring
    simp only [this]
    ring
  have remb : ∀ (m : ℕ) (p S : Fin m → ℝ), (∀ i, 0 ≤ p i) →
      ‖(Finset.univ : Finset (Fin m)).sum (fun i => ((p i : ℝ) : ℂ) * (Complex.exp ((S i : ℂ) * Complex.I) -
          (Finset.range (2 * r)).sum (fun a => (((S i : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ))))‖ ≤
        ((Finset.univ : Finset (Fin m)).sum (fun i => p i * (S i) ^ (2 * r))) / (Nat.factorial (2 * r) : ℝ) := by
    intro m p S hp
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hp i)
    have := T (S i) (2 * r)
    rwa [Even.pow_abs (by exact even_two_mul r)] at this
  rw [split, split]
  have hR1 := remb m1 p1 S1 hp1
  have hR2 := remb m2 p2 S2 hp2
  set M1 := (Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * (S1 i) ^ (2 * r))
  set M2 := (Finset.univ : Finset (Fin m2)).sum (fun j => p2 j * (S2 j) ^ (2 * r))
  have hM : M1 ≤ M2 + eps_mom := by
    have := hmom (2 * r) (by omega) le_rfl
    have := (abs_le.mp this).2
    linarith
  obtain ⟨k, hk⟩ : ∃ k, 2 * r = k + 1 := ⟨2 * r - 1, by omega⟩
  have hmain : ‖(Finset.range (2 * r)).sum (fun a => (Complex.I ^ a / (Nat.factorial a : ℂ)) *
          (((Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * (S1 i) ^ a) : ℝ) : ℂ)) -
        (Finset.range (2 * r)).sum (fun a => (Complex.I ^ a / (Nat.factorial a : ℂ)) *
          (((Finset.univ : Finset (Fin m2)).sum (fun i => p2 i * (S2 i) ^ a) : ℝ) : ℂ))‖ ≤
      (Finset.range (2 * r)).sum (fun a => eps_mom / (Nat.factorial a : ℝ)) - eps_mom := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [hk, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ‖Complex.I ^ 0 / (Nat.factorial 0 : ℂ) * (((Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * (S1 i) ^ 0) : ℝ) : ℂ) -
        Complex.I ^ 0 / (Nat.factorial 0 : ℂ) * (((Finset.univ : Finset (Fin m2)).sum (fun i => p2 i * (S2 i) ^ 0) : ℝ) : ℂ)‖ = 0 := by
      simp [hs1, hs2]
    rw [h0]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, add_zero, add_sub_cancel_right]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [← mul_sub, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, Complex.norm_natCast,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_div_mul_eq_div]
    have hpos : (0 : ℝ) < (Nat.factorial (a + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_div_iff_of_pos_right hpos]
    exact hmom (a + 1) (by omega) (by simp at ha; omega)
  have hexp : (Finset.range (2 * r + 1)).sum (fun a => (1 : ℝ) ^ a / (Nat.factorial a : ℝ)) ≤ Real.exp 1 :=
    Real.sum_le_exp_of_nonneg (by norm_num) _
  simp only [one_pow] at hexp
  rw [Finset.sum_range_succ] at hexp
  have hfs : (Finset.range (2 * r)).sum (fun a => eps_mom / (Nat.factorial a : ℝ)) =
      eps_mom * (Finset.range (2 * r)).sum (fun a => 1 / (Nat.factorial a : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  rw [hfs] at hmain
  have hf2 : (0 : ℝ) < (Nat.factorial (2 * r) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  calc _ = ‖(Finset.range (2 * r)).sum (fun a => (Complex.I ^ a / (Nat.factorial a : ℂ)) *
          (((Finset.univ : Finset (Fin m1)).sum (fun i => p1 i * (S1 i) ^ a) : ℝ) : ℂ)) -
        (Finset.range (2 * r)).sum (fun a => (Complex.I ^ a / (Nat.factorial a : ℂ)) *
          (((Finset.univ : Finset (Fin m2)).sum (fun i => p2 i * (S2 i) ^ a) : ℝ) : ℂ)) +
        ((Finset.univ : Finset (Fin m1)).sum (fun i => ((p1 i : ℝ) : ℂ) * (Complex.exp ((S1 i : ℂ) * Complex.I) -
          (Finset.range (2 * r)).sum (fun a => (((S1 i : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ)))) -
         (Finset.univ : Finset (Fin m2)).sum (fun i => ((p2 i : ℝ) : ℂ) * (Complex.exp ((S2 i : ℂ) * Complex.I) -
          (Finset.range (2 * r)).sum (fun a => (((S2 i : ℂ) * Complex.I) ^ a) / (Nat.factorial a : ℂ)))))‖ := by
        congr 1
        ring
    _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add le_rfl (norm_sub_le _ _)).trans ?_
        have e1 : M1 / (Nat.factorial (2 * r) : ℝ) ≤ (M2 + eps_mom) / (Nat.factorial (2 * r) : ℝ) :=
          div_le_div_of_nonneg_right hM hf2.le
        have e2 : eps_mom * (Finset.range (2 * r)).sum (fun a => 1 / (Nat.factorial a : ℝ)) - eps_mom +
            eps_mom / (Nat.factorial (2 * r) : ℝ) ≤ Real.exp 1 * eps_mom := by
          have : eps_mom * ((Finset.range (2 * r)).sum (fun a => 1 / (Nat.factorial a : ℝ)) + 1 / (Nat.factorial (2 * r) : ℝ)) ≤ eps_mom * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hexp heps
          have h3 : eps_mom / (Nat.factorial (2 * r) : ℝ) = eps_mom * (1 / (Nat.factorial (2 * r) : ℝ)) := by ring
          nlinarith
        have e3 : (M2 + eps_mom) / (Nat.factorial (2 * r) : ℝ) = M2 / (Nat.factorial (2 * r) : ℝ) + eps_mom / (Nat.factorial (2 * r) : ℝ) := by ring
        have e4 : 2 * M2 / (Nat.factorial (2 * r) : ℝ) = M2 / (Nat.factorial (2 * r) : ℝ) + M2 / (Nat.factorial (2 * r) : ℝ) := by ring
        rw [e4]
        linarith
