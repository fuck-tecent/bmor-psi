import Mathlib

/-! Lemma 4.1, part A: generic one-dimensional tools.
* `Bd f n A a t`: the derivatives of order `i ≤ n` of `f` at `t` are at most `A a^i`; it is stable
  under products (Leibniz) and composition (Faa di Bruno, `norm_iteratedFDeriv_comp_le`).
* derivatives of `c₁ exp (a₁ t + b₁) + c₂ exp (a₂ t + b₂)` and of `u ↦ exp (i u)`;
* the decay of the Fourier transform of a smooth function supported in an interval,
  from `Real.one_add_pow_mul_norm_fourier_le`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

theorem nat_le_smooth (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

/-- Derivative bounds at a point. -/
def Bd (f : ℝ → ℂ) (n : ℕ) (A a t : ℝ) : Prop :=
  ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f t‖ ≤ A * a ^ i

theorem Bd.mul {f g : ℝ → ℂ} {n : ℕ} {A a B b t : ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (h1 : Bd f n A a t) (h2 : Bd g n B b t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Bd (fun x => f x * g x) n (A * B) (a + b) t := by
  intro i hi
  refine le_trans (norm_iteratedFDeriv_mul_le hf hg t (nat_le_smooth i)) ?_
  calc ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f t‖ *
        ‖iteratedFDeriv ℝ (i - j) g t‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * a ^ j) * (B * b ^ (i - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have e1 := h1 j (by omega)
        have e2 := h2 (i - j) (by omega)
        have c0 : (0 : ℝ) ≤ (i.choose j : ℝ) := by positivity
        apply mul_le_mul (mul_le_mul_of_nonneg_left e1 c0) e2 (norm_nonneg _)
        positivity
    _ = A * B * (a + b) ^ i := by
        rw [add_pow, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring

theorem Bd.comp {g : ℝ → ℂ} {f : ℝ → ℝ} {n : ℕ} {C D t : ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hn : n ≤ 8)
    (hC : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (f t)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f t‖ ≤ D ^ i) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) :
    Bd (g ∘ f) n ((Nat.factorial 8 : ℝ) * C) D t := by
  intro i hi
  have h := norm_iteratedFDeriv_comp_le hg hf (nat_le_smooth i) t
    (fun j hj => hC j (le_trans hj hi)) (fun j hj1 hj2 => hD j hj1 (le_trans hj2 hi))
  refine le_trans h ?_
  have hfac : ((Nat.factorial i : ℕ) : ℝ) ≤ (Nat.factorial 8 : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hDi : 0 ≤ D ^ i := pow_nonneg hD0 i
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hC0) hDi

/-- Derivatives of a combination of two exponentials. -/
theorem iteratedDeriv_exp2 (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) =
      fun t => c₁ * a₁ ^ n * Real.exp (a₁ * t + b₁) + c₂ * a₂ ^ n * Real.exp (a₂ * t + b₂) := by
  induction n with
  | zero => ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have h1 : HasDerivAt (fun t => a₁ * t + b₁) a₁ t := by
      simpa using ((hasDerivAt_id t).const_mul a₁).add_const b₁
    have h2 : HasDerivAt (fun t => a₂ * t + b₂) a₂ t := by
      simpa using ((hasDerivAt_id t).const_mul a₂).add_const b₂
    have h := ((h1.exp).const_mul (c₁ * a₁ ^ n)).add ((h2.exp).const_mul (c₂ * a₂ ^ n))
    convert h.deriv using 1
    ring

theorem contDiff_exp2 (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) := by
  fun_prop

/-- The bound for the derivatives of a combination of two exponentials with `|a_j| ≤ 1`. -/
theorem norm_iteratedFDeriv_exp2_le (c₁ a₁ b₁ c₂ a₂ b₂ : ℝ) (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1)
    (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n
        (fun t => c₁ * Real.exp (a₁ * t + b₁) + c₂ * Real.exp (a₂ * t + b₂)) t‖ ≤
      |c₁| * Real.exp (a₁ * t + b₁) + |c₂| * Real.exp (a₂ * t + b₂) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp2, Real.norm_eq_abs]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  have p1 : |a₁| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) ha₁
  have p2 : |a₂| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) ha₂
  have e1 := Real.exp_pos (a₁ * t + b₁)
  have e2 := Real.exp_pos (a₂ * t + b₂)
  have q1 : |c₁| * |a₁| ^ n * Real.exp (a₁ * t + b₁) ≤ |c₁| * Real.exp (a₁ * t + b₁) := by
    have := mul_le_mul_of_nonneg_left p1 (abs_nonneg c₁)
    nlinarith
  have q2 : |c₂| * |a₂| ^ n * Real.exp (a₂ * t + b₂) ≤ |c₂| * Real.exp (a₂ * t + b₂) := by
    have := mul_le_mul_of_nonneg_left p2 (abs_nonneg c₂)
    nlinarith
  linarith

/-- `u ↦ exp (i u)`. -/
theorem iteratedDeriv_expI (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => Complex.exp (I * (u : ℂ))) =
      fun u : ℝ => I ^ n * Complex.exp (I * (u : ℂ)) := by
  induction n with
  | zero => ext u; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    have h1 : HasDerivAt (fun u : ℝ => I * (u : ℂ)) I u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul I
    have h := (h1.cexp).const_mul (I ^ n)
    rw [h.deriv]
    ring

theorem contDiff_expI : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Complex.exp (I * (u : ℂ))) :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem norm_iteratedFDeriv_expI (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n (fun u : ℝ => Complex.exp (I * (u : ℂ))) u‖ = 1 := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_expI, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_exp]
  simp

/-- The real-valued smooth functions with bounded derivatives, cast to `ℂ`. -/
theorem norm_iteratedFDeriv_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ n (fun u => ((f u : ℝ) : ℂ)) u‖ = ‖iteratedFDeriv ℝ n f u‖ := by
  have h := LinearIsometry.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (x := u) (f := f) ofRealLI
    (hf.contDiffAt) (nat_le_smooth n)
  exact h

/-- Integral of a function supported in `[lo, hi]` and bounded by `c`. -/
theorem integral_norm_le_of_supp (g : ℝ → ℂ) (lo hi c : ℝ) (hlh : lo ≤ hi)
    (hs : ∀ t, g t ≠ 0 → lo ≤ t ∧ t ≤ hi) (hc : ∀ t, ‖g t‖ ≤ c) :
    ∫ t, ‖g t‖ ≤ c * (hi - lo) := by
  have h0 : ∀ t, t ∉ Set.Icc lo hi → ‖g t‖ = 0 := by
    intro t ht
    by_contra h
    exact ht (hs t (fun h' => h (by rw [h', norm_zero])))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc lo hi)
    (f := fun t => ‖g t‖) (C := c) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun t _ => by rw [norm_norm]; exact hc t)
  rw [Real.volume_real_Icc_of_le hlh] at h1
  exact le_trans (le_abs_self _) (by rw [← Real.norm_eq_abs]; exact h1)

/-- Fourier decay of a smooth function supported in `[lo, hi]`, bounded by `1`, with eighth
derivative bounded by `B`. -/
theorem fourier_decay (φ : ℝ → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (lo hi : ℝ) (hlh : lo ≤ hi)
    (hs : ∀ t, φ t ≠ 0 → lo ≤ t ∧ t ≤ hi) (h0 : ∀ t, ‖φ t‖ ≤ 1) (B : ℝ)
    (h8 : ∀ t, ‖iteratedDeriv 8 φ t‖ ≤ B) (u : ℝ) :
    (1 + |u| ^ 8) * ‖FourierTransform.fourier φ u‖ ≤
      (hi - lo) * (1 + ((2 * Real.pi) ^ 8)⁻¹ * B) := by
  have hsub : tsupport φ ⊆ Set.Icc lo hi := closure_minimal (fun y hy => hs y hy) isClosed_Icc
  have hcs : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hsub
  have hsupk : ∀ k : ℕ, Function.support (iteratedDeriv k φ) ⊆ tsupport φ := by
    intro k t ht
    apply support_iteratedFDeriv_subset (𝕜 := ℝ) k
    intro h2
    apply ht
    show iteratedDeriv k φ t = 0
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2, norm_zero]
  have hint : ∀ k ≤ 8, Integrable (iteratedDeriv k φ) := by
    intro k _
    apply Continuous.integrable_of_hasCompactSupport
    · exact hφ.continuous_iteratedDeriv k (nat_le_smooth k)
    · exact hcs.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (hsupk k) (isClosed_tsupport φ))
  have h := Real.one_add_pow_mul_norm_fourier_le (hφ.of_le (nat_le_smooth 8)) hint u
  refine le_trans h ?_
  have i1 := integral_norm_le_of_supp φ lo hi 1 hlh hs h0
  have hs8 : ∀ t, iteratedDeriv 8 φ t ≠ 0 → lo ≤ t ∧ t ≤ hi := by
    intro t ht
    have h1 : iteratedFDeriv ℝ 8 φ t ≠ 0 := by
      intro h2
      apply ht
      rw [← norm_eq_zero, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h2, norm_zero]
    have h2 : t ∈ tsupport φ := support_iteratedFDeriv_subset 8 h1
    have h3 : tsupport φ ⊆ Set.Icc lo hi := by
      apply closure_minimal _ isClosed_Icc
      intro y hy
      exact hs y hy
    exact h3 h2
  have i2 := integral_norm_le_of_supp (iteratedDeriv 8 φ) lo hi B hlh hs8 h8
  have hpi : 0 < ((2 * Real.pi) ^ 8)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left i2 hpi.le
  nlinarith

end KcShiftTII.L41
