import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryTransfer

/- PressureTaylor -/
section

/-! Degree-9 Taylor majorant of `exp (Re (s * ph x))` (round29 `pressure.md`, equation (1)).

* `exp_re_le_TB`: the pointwise bound `exp (Re (s * ph x)) ≤ TB s x` for `‖s‖ ≤ 4/3`.
* `TB_eq_E`: `TB s x` is the trigonometric polynomial `E (beta s) x` on frequencies `-9..9`.
* `norm_beta_le`: the phase-free coefficient bound `‖beta s h‖ ≤ bR h ‖s‖`. -/

namespace GBLin.Pressure

open Finset

/-- Fourier coefficients of the Taylor majorant `TB s`. -/
noncomputable def beta (s : ℂ) (h : ℤ) : ℂ :=
  (∑ k ∈ Finset.range 10, ∑ m ∈ Finset.range (k + 1),
      if 2 * (m : ℤ) - k = h then
        ((k.choose m : ℂ) / (2 ^ k * (k.factorial : ℂ))) * s ^ m * (starRingEnd ℂ s) ^ (k - m)
      else 0) +
    if h = 0 then ((4 * ‖s‖ ^ 10 / ((10 : ℕ).factorial : ℝ) : ℝ) : ℂ) else 0

private lemma ptay_norm_ph (x : ℝ) : ‖GBLin.ph x‖ = 1 := by
  unfold GBLin.ph
  exact Complex.norm_exp_ofReal_mul_I _

theorem exp_re_le_TB (s : ℂ) (x : ℝ) (hs : ‖s‖ ≤ 4 / 3) :
    Real.exp ((s * GBLin.ph x).re) ≤ TB s x := by
  unfold TB
  set y := (s * GBLin.ph x).re
  have hyabs : |y| ≤ ‖s‖ := by
    calc |y| ≤ ‖s * GBLin.ph x‖ := Complex.abs_re_le_norm _
      _ = ‖s‖ := by rw [norm_mul, ptay_norm_ph, mul_one]
  have hyn : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hb := Complex.exp_bound' (x := (y : ℂ)) (n := 10) (by
    rw [hyn]
    have : |y| ≤ 4 / 3 := hyabs.trans hs
    norm_num
    linarith)
  have hcast : Complex.exp (y : ℂ) - ∑ m ∈ range 10, (y : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp y - ∑ m ∈ range 10, y ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast [Complex.ofReal_exp]
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hyn] at hb
  have h1 := le_abs_self (Real.exp y - ∑ m ∈ range 10, y ^ m / (m.factorial : ℝ))
  have h2 : |y| ^ 10 ≤ ‖s‖ ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hyabs 10
  have h3 : (0 : ℝ) < ((10 : ℕ).factorial : ℝ) := by positivity
  have h4 : |y| ^ 10 / ((10 : ℕ).factorial : ℝ) * 2 ≤ 4 * ‖s‖ ^ 10 / ((10 : ℕ).factorial : ℝ) := by
    have h5 : |y| ^ 10 * 2 ≤ 4 * ‖s‖ ^ 10 := by nlinarith [pow_nonneg (norm_nonneg s) 10]
    calc |y| ^ 10 / ((10 : ℕ).factorial : ℝ) * 2 = (|y| ^ 10 * 2) / ((10 : ℕ).factorial : ℝ) := by
          ring
      _ ≤ (4 * ‖s‖ ^ 10) / ((10 : ℕ).factorial : ℝ) := by gcongr
  linarith

private lemma ptay_conj_ph (x : ℝ) :
    (starRingEnd ℂ) (GBLin.ph x) = GBLin.ph (-x) := by
  unfold GBLin.ph
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

private lemma ptay_ph_pow (x : ℝ) (n : ℕ) : GBLin.ph x ^ n = GBLin.ph (n * x) := by
  unfold GBLin.ph
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma ptay_ph_mono (x : ℝ) {k m : ℕ} (hmk : m ≤ k) :
    GBLin.ph x ^ m * (starRingEnd ℂ (GBLin.ph x)) ^ (k - m) =
      GBLin.ph (((2 * (m : ℤ) - k : ℤ) : ℝ) * x) := by
  rw [ptay_conj_ph, ptay_ph_pow, ptay_ph_pow, ← GBLin.ph_add]
  congr 1
  push_cast [Nat.cast_sub hmk]
  ring

/-- The `(k, m)` term of `beta`. -/
private noncomputable def ptayF (s : ℂ) (k m : ℕ) : ℂ :=
  ((k.choose m : ℂ) / (2 ^ k * (k.factorial : ℂ))) * s ^ m * (starRingEnd ℂ s) ^ (k - m)

private lemma ptay_lhs (s : ℂ) (x : ℝ) (C : ℝ) :
    ((∑ k ∈ range 10, (s * GBLin.ph x).re ^ k / (k.factorial : ℝ) + C : ℝ) : ℂ) =
      (∑ k ∈ range 10, ∑ m ∈ range (k + 1),
        ptayF s k m * GBLin.ph (((2 * (m : ℤ) - k : ℤ) : ℝ) * x)) + (C : ℂ) := by
  push_cast
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_eq_add_conj, div_pow, div_div, add_pow, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key := ptay_ph_mono x hmk
  push_cast at key
  rw [← key, ptayF]
  simp only [map_mul, mul_pow]
  ring

private lemma ptay_rhs (s : ℂ) (x : ℝ) (C : ℂ) :
    (∑ i ∈ Icc (-9 : ℤ) 9,
      ((∑ k ∈ range 10, ∑ m ∈ range (k + 1),
        if 2 * (m : ℤ) - k = i then ptayF s k m else 0) +
        if i = 0 then C else 0) * GBLin.ph ((i : ℝ) * x)) =
      (∑ k ∈ range 10, ∑ m ∈ range (k + 1),
        ptayF s k m * GBLin.ph (((2 * (m : ℤ) - k : ℤ) : ℝ) * x)) + C := by
  simp_rw [add_mul, sum_add_distrib, sum_mul, ite_mul, zero_mul]
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    have hk' := mem_range.mp hk
    have hm' := mem_range.mp hm
    have hmem : 2 * (m : ℤ) - k ∈ Icc (-9 : ℤ) 9 := by
      rw [mem_Icc]
      constructor <;> omega
    rw [sum_ite_eq_of_mem _ _ _ hmem]
  · rw [sum_ite_eq_of_mem' _ _ _ (by simp)]
    simp [GBLin.ph]

theorem TB_eq_E (s : ℂ) (x : ℝ) : ((TB s x : ℝ) : ℂ) = E (beta s) x := by
  unfold TB E beta
  exact (ptay_lhs s x _).trans (ptay_rhs s x _).symm

theorem norm_beta_le (s : ℂ) (h : ℤ) : ‖beta s h‖ ≤ bR h ‖s‖ := by
  have hR : bR h ‖s‖ =
      (∑ k ∈ range 10, (bq h k : ℝ) * ‖s‖ ^ k) + (bq h 10 : ℝ) * ‖s‖ ^ 10 := by
    unfold bR
    exact sum_range_succ _ 10
  rw [hR, beta]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · refine le_trans (norm_sum_le _ _) (sum_le_sum fun k hk => ?_)
    have hk10 : k < 10 := mem_range.mp hk
    refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
    rw [bq, ite_eq_left hk10, Rat.cast_sum, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
    split_ifs with hc
    · have hpow : ‖s‖ ^ m * ‖s‖ ^ (k - m) = ‖s‖ ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hmk]
      rw [← hpow]
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_conj, Complex.norm_natCast,
        Complex.norm_two]
      push_cast
      ring
    · simp
  · by_cases hh : h = 0
    · subst hh
      have hb : ((bq 0 10 : ℚ) : ℝ) = 4 / ((10 : ℕ).factorial : ℝ) := by simp [bq]
      have hpos : (0 : ℝ) ≤ 4 * ‖s‖ ^ 10 / ((10 : ℕ).factorial : ℝ) := by positivity
      rw [ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos, hb]
      apply le_of_eq
      ring
    · simp [bq, hh]

end GBLin.Pressure

end

/- PressureTransfer -/
section

/-! Transfer identity for products of dilated trigonometric polynomials:
`∫₀¹ ∏_{j=1}^n E (β j) (2^j t) dt = chain β d0 n 0`.
The orthogonality computation `trf_integral_ph` is adapted from
`Conjectures/Goldbach/ContinuousParseval.lean`. -/

namespace GBLin.Pressure

open Finset

private theorem trf_ph_int (k : ℤ) : GBLin.ph (k : ℝ) = 1 := by
  unfold GBLin.ph
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private theorem trf_ph_half : GBLin.ph (1 / 2 : ℝ) = -1 := by
  unfold GBLin.ph
  have h : (((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

private theorem trf_continuous_ph : Continuous GBLin.ph := by
  unfold GBLin.ph
  fun_prop

theorem continuous_E (c : ℤ → ℂ) : Continuous (E c) := by
  unfold E
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (trf_continuous_ph.comp (continuous_const.mul continuous_id)))

private theorem trf_integral_ph (k : ℤ) :
    ∫ t in (0 : ℝ)..1, GBLin.ph ((k : ℝ) * t) = if k = 0 then 1 else 0 := by
  have hrewrite : ∫ t in (0 : ℝ)..1, GBLin.ph ((k : ℝ) * t) =
      ∫ t in (0 : ℝ)..1, Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * (t : ℂ)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    unfold GBLin.ph
    congr 1
    push_cast
    ring
  rw [hrewrite]
  by_cases hk : k = 0
  · subst hk
    simp
  · have hkr : (k : ℝ) ≠ 0 := by
      intro hzero
      exact hk (by exact_mod_cast hzero)
    have h1 : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkr
    have hc : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have h2 : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast h1
      exact mul_ne_zero h2 Complex.I_ne_zero
    have hval : Complex.exp ((((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * Complex.I) = 1 := by
      have hone := trf_ph_int k
      unfold GBLin.ph at hone
      exact hone
    rw [integral_exp_mul_complex hc]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hval,
      sub_self, zero_div, hk, ite_false]

private theorem trf_integral_E (c : ℤ → ℂ) : ∫ t in (0 : ℝ)..1, E c t = c 0 := by
  have hcont : ∀ i : ℤ, Continuous (fun t : ℝ => c i * GBLin.ph ((i : ℝ) * t)) := fun i =>
    continuous_const.mul (trf_continuous_ph.comp (continuous_const.mul continuous_id))
  unfold E
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, trf_integral_ph, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

private theorem trf_E_add_int (c : ℤ → ℂ) (t : ℝ) (k : ℤ) : E c (t + k) = E c t := by
  unfold E
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show (i : ℝ) * (t + k) = i * t + ((i * k : ℤ) : ℝ) by push_cast; ring, GBLin.ph_add,
    trf_ph_int, mul_one]

private theorem trf_E_d0 (t : ℝ) : E d0 t = 1 := by
  unfold E d0
  rw [Finset.sum_eq_single 0]
  · simp [GBLin.ph]
  · intro i _ hi
    simp [hi]
  · intro h
    exfalso
    exact h (by simp)

private theorem trf_key (c β : ℤ → ℂ) (u : ℝ) (i h : ℤ) (hi : i ∈ Icc (-9 : ℤ) 9)
    (hh : h ∈ Icc (-9 : ℤ) 9) :
    (c i * GBLin.ph ((i : ℝ) * (u / 2)) * (β h * GBLin.ph ((h : ℝ) * (u / 2))) +
      c i * GBLin.ph ((i : ℝ) * ((u + 1) / 2)) * (β h * GBLin.ph ((h : ℝ) * ((u + 1) / 2)))) / 2 =
    ∑ m ∈ Icc (-9 : ℤ) 9, (if h = 2 * m - i then c i * β h * GBLin.ph ((m : ℝ) * u) else 0) := by
  rw [Finset.mem_Icc] at hi hh
  rcases Int.even_or_odd (i + h) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hr' : (i : ℝ) + h = r + r := by exact_mod_cast hr
    have e1 : GBLin.ph ((i : ℝ) * (u / 2)) * GBLin.ph ((h : ℝ) * (u / 2)) =
        GBLin.ph ((r : ℝ) * u) := by
      rw [← GBLin.ph_add]
      congr 1
      linear_combination (u / 2) * hr'
    have e2 : GBLin.ph ((i : ℝ) * ((u + 1) / 2)) * GBLin.ph ((h : ℝ) * ((u + 1) / 2)) =
        GBLin.ph ((r : ℝ) * u) := by
      rw [← GBLin.ph_add, show (i : ℝ) * ((u + 1) / 2) + h * ((u + 1) / 2) = r * u + r by
        linear_combination ((u + 1) / 2) * hr', GBLin.ph_add, trf_ph_int r, mul_one]
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left (by omega)]
      linear_combination (c i * β h / 2) * (e1 + e2)
    · intro m _ hm
      exact ite_eq_right (by omega)
    · intro hr0
      exfalso
      apply hr0
      rw [Finset.mem_Icc]
      omega
  · have hr' : (i : ℝ) + h = 2 * r + 1 := by exact_mod_cast hr
    have e1 : GBLin.ph ((i : ℝ) * ((u + 1) / 2)) * GBLin.ph ((h : ℝ) * ((u + 1) / 2)) =
        -(GBLin.ph ((i : ℝ) * (u / 2)) * GBLin.ph ((h : ℝ) * (u / 2))) := by
      rw [← GBLin.ph_add, ← GBLin.ph_add, show (i : ℝ) * ((u + 1) / 2) + h * ((u + 1) / 2) =
        ((i : ℝ) * (u / 2) + h * (u / 2) + r) + 1 / 2 by linear_combination (1 / 2) * hr',
        GBLin.ph_add, GBLin.ph_add _ (r : ℝ), trf_ph_int r, trf_ph_half]
      ring
    rw [Finset.sum_eq_zero]
    · linear_combination (c i * β h / 2) * e1
    · intro m _
      exact ite_eq_right (by omega)

theorem trf_avg_E (c β : ℤ → ℂ) (u : ℝ) :
    (E c (u / 2) * E β (u / 2) + E c ((u + 1) / 2) * E β ((u + 1) / 2)) / 2 = E (T β c) u := by
  have lhs : (E c (u / 2) * E β (u / 2) + E c ((u + 1) / 2) * E β ((u + 1) / 2)) / 2 =
      ∑ i ∈ Icc (-9 : ℤ) 9, ∑ h ∈ Icc (-9 : ℤ) 9,
        (c i * GBLin.ph ((i : ℝ) * (u / 2)) * (β h * GBLin.ph ((h : ℝ) * (u / 2))) +
          c i * GBLin.ph ((i : ℝ) * ((u + 1) / 2)) *
            (β h * GBLin.ph ((h : ℝ) * ((u + 1) / 2)))) / 2 := by
    unfold E
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have hm : ∀ m i : ℤ, c i * (if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0) *
      GBLin.ph ((m : ℝ) * u) = ∑ h ∈ Icc (-9 : ℤ) 9,
        (if h = 2 * m - i then c i * β h * GBLin.ph ((m : ℝ) * u) else 0) := by
    intro m i
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc]
    split_ifs <;> ring
  have rhs : E (T β c) u = ∑ i ∈ Icc (-9 : ℤ) 9, ∑ h ∈ Icc (-9 : ℤ) 9, ∑ m ∈ Icc (-9 : ℤ) 9,
      (if h = 2 * m - i then c i * β h * GBLin.ph ((m : ℝ) * u) else 0) := by
    unfold E T
    have step1 : ∑ m ∈ Icc (-9 : ℤ) 9, (∑ i ∈ Icc (-9 : ℤ) 9,
        c i * (if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0)) *
          GBLin.ph ((m : ℝ) * u) = ∑ m ∈ Icc (-9 : ℤ) 9, ∑ i ∈ Icc (-9 : ℤ) 9,
        ∑ h ∈ Icc (-9 : ℤ) 9, (if h = 2 * m - i then c i * β h * GBLin.ph ((m : ℝ) * u) else 0) := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => hm m i)
    rw [step1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
  rw [lhs, rhs]
  exact Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun h hh => trf_key c β u i h hi hh))

/-- Halving substitution: for a `1`-periodic continuous `G`,
`∫₀¹ f t G (2t) dt = ∫₀¹ ((f (u/2) + f ((u+1)/2)) / 2) G u du`. -/
private theorem trf_transfer (f G : ℝ → ℂ) (hf : Continuous f) (hG : Continuous G)
    (hper : ∀ u, G (u + 1) = G u) :
    ∫ t in (0 : ℝ)..1, f t * G (2 * t) =
      ∫ u in (0 : ℝ)..1, ((f (u / 2) + f ((u + 1) / 2)) / 2) * G u := by
  have hkc : Continuous (fun u : ℝ => f (u / 2) * G u) :=
    (hf.comp (continuous_id.div_const 2)).mul hG
  have hsc : Continuous (fun u : ℝ => f ((u + 1) / 2) * G u) :=
    (hf.comp ((continuous_id.add continuous_const).div_const 2)).mul hG
  have h1 : ∫ t in (0 : ℝ)..1, f t * G (2 * t) =
      ∫ t in (0 : ℝ)..1, f (2 * t / 2) * G (2 * t) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [mul_div_cancel_left₀ t (two_ne_zero' ℝ)]
  have h2 : ∫ x in (0 : ℝ)..1, f ((x + 1) / 2) * G x = ∫ x in (1 : ℝ)..2, f (x / 2) * G x := by
    have e : ∫ x in (0 : ℝ)..1, f ((x + 1) / 2) * G x =
        ∫ x in (0 : ℝ)..1, f ((x + 1) / 2) * G (x + 1) := by
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [hper]
    rw [e, intervalIntegral.integral_comp_add_right (fun u : ℝ => f (u / 2) * G u) (1 : ℝ),
      zero_add, one_add_one_eq_two]
  rw [h1, intervalIntegral.integral_comp_mul_left (fun u : ℝ => f (u / 2) * G u) two_ne_zero,
    mul_zero, mul_one, ← intervalIntegral.integral_add_adjacent_intervals
      (hkc.intervalIntegrable 0 1) (hkc.intervalIntegrable 1 2), ← h2,
    ← intervalIntegral.integral_add (hkc.intervalIntegrable 0 1) (hsc.intervalIntegrable 0 1),
    Complex.real_smul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  push_cast
  ring

private theorem trf_step (c b : ℤ → ℂ) (G : ℝ → ℂ) (hG : Continuous G)
    (hper : ∀ v, G (v + 1) = G v) :
    ∫ u in (0 : ℝ)..1, E c u * E b u * G (2 * u) = ∫ u in (0 : ℝ)..1, E (T b c) u * G u := by
  rw [trf_transfer (fun t => E c t * E b t) G ((continuous_E c).mul (continuous_E b)) hG hper]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  rw [trf_avg_E]

private theorem trf_chain_shift (β : ℕ → ℤ → ℂ) (c : ℤ → ℂ) (n : ℕ) :
    chain (fun j => β (j + 1)) (T (β 1) c) n = chain β c (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show T (β (n + 1 + 1)) (chain (fun j => β (j + 1)) (T (β 1) c) n) =
      T (β (n + 1 + 1)) (chain β c (n + 1))
    rw [ih]

private theorem trf_prod_cont (β : ℕ → ℤ → ℂ) (n : ℕ) :
    Continuous (fun v : ℝ => ∏ j ∈ range n, E (β j) (((2 ^ j : ℕ) : ℝ) * v)) :=
  continuous_finsetProd _ (fun _ _ => (continuous_E _).comp (continuous_const.mul continuous_id))

private theorem trf_prod_per (β : ℕ → ℤ → ℂ) (n : ℕ) (v : ℝ) :
    ∏ j ∈ range n, E (β j) (((2 ^ j : ℕ) : ℝ) * (v + 1)) =
      ∏ j ∈ range n, E (β j) (((2 ^ j : ℕ) : ℝ) * v) := by
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [show ((2 ^ j : ℕ) : ℝ) * (v + 1) = ((2 ^ j : ℕ) : ℝ) * v + (((2 ^ j : ℕ) : ℤ) : ℝ) by
    push_cast; ring]
  exact trf_E_add_int _ _ _

private theorem trf_main (n : ℕ) : ∀ (β : ℕ → ℤ → ℂ) (c : ℤ → ℂ),
    ∫ u in (0 : ℝ)..1, E c u * ∏ j ∈ range n, E (β (j + 1)) (((2 ^ j : ℕ) : ℝ) * u) =
      chain β c n 0 := by
  induction n with
  | zero =>
    intro β c
    simp only [Finset.prod_range_zero, mul_one]
    exact trf_integral_E c
  | succ n ih =>
    intro β c
    have h1 : ∫ u in (0 : ℝ)..1, E c u * ∏ j ∈ range (n + 1), E (β (j + 1)) (((2 ^ j : ℕ) : ℝ) * u) =
        ∫ u in (0 : ℝ)..1, E c u * E (β 1) u *
          ∏ j ∈ range n, E (β (j + 1 + 1)) (((2 ^ j : ℕ) : ℝ) * (2 * u)) := by
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      rw [Finset.prod_range_succ']
      have hp : ∏ j ∈ range n, E (β (j + 1 + 1)) (((2 ^ (j + 1) : ℕ) : ℝ) * u) =
          ∏ j ∈ range n, E (β (j + 1 + 1)) (((2 ^ j : ℕ) : ℝ) * (2 * u)) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        congr 1
        push_cast
        ring
      rw [hp]
      simp only [zero_add, pow_zero, Nat.cast_one, one_mul]
      ring
    rw [h1, trf_step c (β 1) _ (trf_prod_cont (fun j => β (j + 1 + 1)) n)
      (trf_prod_per (fun j => β (j + 1 + 1)) n), ← trf_chain_shift β c n]
    exact ih (fun j => β (j + 1)) (T (β 1) c)

private theorem trf_prod_Icc (F : ℕ → ℂ) (n : ℕ) :
    ∏ j ∈ Icc 1 n, F j = ∏ j ∈ range n, F (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.prod_Icc_succ_top (by omega)]

theorem integral_prod_E (n : ℕ) (β : ℕ → ℤ → ℂ) :
    ∫ t in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, E (β j) (((2 ^ j : ℕ) : ℝ) * t) = chain β d0 n 0 := by
  have h1 : ∫ t in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, E (β j) (((2 ^ j : ℕ) : ℝ) * t) =
      ∫ t in (0:ℝ)..1, E d0 t * ∏ j ∈ range n, E (β (j + 1)) (((2 ^ j : ℕ) : ℝ) * (2 * t)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [trf_E_d0, one_mul, trf_prod_Icc]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    congr 1
    push_cast
    ring
  rw [h1, trf_transfer (E d0) _ (continuous_E d0) (trf_prod_cont (fun j => β (j + 1)) n)
    (trf_prod_per (fun j => β (j + 1)) n), ← trf_main n β d0]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  simp only [trf_E_d0]
  norm_num

end GBLin.Pressure

end

/- PressureDominate -/
section

/-! Domination of the pressure chain by the folded nonnegative transfer matrix `Mm`
(round29 `pressure.md`): symmetry and nonnegativity of `bq` and `bR`, the bound
`lam r ≤ exp (2κ r²)`, and the chain bound `‖chain β d0 n 0‖ ≤ exp (κ ∑ r_j²)` under
the finite matrix inequality `MatrixBound`, with `κ = 941/2500`. -/

namespace GBLin.Pressure

open Finset

theorem bq_neg (h : ℤ) (k : ℕ) : bq (-h) k = bq h k := by
  unfold bq
  by_cases hk : k < 10
  · rw [ite_eq_left hk, ite_eq_left hk]
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e : k + 1 - 1 - j = k - j := by omega
    rw [e, Nat.choose_symm hjk]
    have hc : (2 * ((k - j : ℕ) : ℤ) - k = -h) ↔ (2 * (j : ℤ) - k = h) := by omega
    by_cases h1 : 2 * (j : ℤ) - k = h
    · rw [ite_eq_left (hc.mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h2 => h1 (hc.mp h2)), ite_eq_right h1]
  · rw [ite_eq_right hk, ite_eq_right hk]
    simp only [neg_eq_zero]

theorem bq_nonneg (h : ℤ) (k : ℕ) : 0 ≤ bq h k := by
  unfold bq
  split_ifs
  · refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs
    · positivity
    · exact le_rfl
  · positivity
  · exact le_rfl

theorem bR_neg (h : ℤ) (r : ℝ) : bR (-h) r = bR h r := by
  simp only [bR, bq_neg]

theorem bR_nonneg (h : ℤ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ bR h r :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Rat.cast_nonneg.mpr (bq_nonneg h k)) (pow_nonneg hr k)

private theorem dom_lam_nonneg (r : ℝ) : 0 ≤ lam r :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem lam_le_exp (r : ℝ) : lam r ≤ Real.exp (2 * (941 / 2500) * r ^ 2) :=
  Real.sum_le_exp_of_nonneg (by positivity) 9

private theorem dom_Mm_nonneg {r : ℝ} (hr : 0 ≤ r) (i j : ℕ) : 0 ≤ Mm r i j := by
  unfold Mm
  refine add_nonneg (bR_nonneg _ hr) ?_
  split_ifs
  · exact bR_nonneg _ hr
  · exact le_rfl

/-- Splitting a sum over `[-9, 9]` into the frequencies `0..9` and their negatives. -/
private theorem dom_sum_Icc (f : ℤ → ℝ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, f i =
      ∑ j ∈ range 10, (f j + if 0 < j then f (-(j : ℤ)) else 0) := by
  have h1 : ∑ i ∈ Icc (-9 : ℤ) 9, f i = ∑ k ∈ range 19, f ((k : ℤ) - 9) := by
    refine Finset.sum_nbij' (fun x => (x + 9).toNat) (fun k => (k : ℤ) - 9) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      omega
    · intro a ha
      simp only [Finset.mem_range] at *
      omega
    · intro a ha
      simp only [Finset.mem_Icc] at *
      congr 1
      omega
  rw [h1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

/-- Folding the `[-9, 9]` convolution into the matrix `Mm`. -/
private theorem dom_fold (r : ℝ) (u : ℕ → ℝ) (m : ℤ) :
    ∑ i ∈ Icc (-9 : ℤ) 9, u i.natAbs * bR (2 * m - i) r =
      ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [dom_sum_Icc]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Mm
  obtain ⟨a, rfl | rfl⟩ : ∃ a : ℕ, m = a ∨ m = -a := ⟨m.natAbs, Int.natAbs_eq m⟩
  · simp only [Int.natAbs_natCast, Int.natAbs_neg, sub_neg_eq_add]
    split_ifs <;> ring
  · have e1 : 2 * (-(a : ℤ)) - (j : ℤ) = -(2 * a + j) := by ring
    have e2 : 2 * (-(a : ℤ)) - -(j : ℤ) = -(2 * a - j) := by ring
    simp only [Int.natAbs_natCast, Int.natAbs_neg, e1, e2, bR_neg]
    split_ifs with hj
    · ring
    · have hj0 : j = 0 := by omega
      subst hj0
      simp only [Nat.cast_zero, add_zero, sub_zero]
      ring

private theorem dom_T (r : ℝ) (hr : 0 ≤ r) (β c : ℤ → ℂ)
    (hβ : ∀ h ∈ Icc (-9 : ℤ) 9, ‖β h‖ ≤ bR h r) (u : ℕ → ℝ)
    (hc : ∀ i ∈ Icc (-9 : ℤ) 9, ‖c i‖ ≤ u i.natAbs) (m : ℤ) :
    ‖T β c m‖ ≤ ∑ j ∈ range 10, Mm r m.natAbs j * u j := by
  rw [← dom_fold r u m]
  unfold T
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul]
  have hb : ‖(if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0)‖ ≤
      bR (2 * m - i) r := by
    split_ifs with h
    · exact hβ _ (Finset.mem_Icc.mpr h)
    · rw [norm_zero]
      exact bR_nonneg _ hr
  exact mul_le_mul (hc i hi) hb (norm_nonneg _) ((norm_nonneg _).trans (hc i hi))

/-- The dominating vectors `v_k = M(r_k) ⋯ M(r_1) e_0`. -/
private noncomputable def domV (r : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i => ∑ j ∈ range 10, Mm (r (k + 1)) i j * domV r k j

private theorem domV_nonneg (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j) :
    ∀ k ≤ n, ∀ i, 0 ≤ domV r k i := by
  intro k
  induction k with
  | zero =>
    intro _ i
    simp only [domV]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ k ih =>
    intro hk i
    simp only [domV]
    refine Finset.sum_nonneg fun j _ =>
      mul_nonneg (dom_Mm_nonneg (hr (k + 1) ?_) i j) (ih (by omega) j)
    exact Finset.mem_Icc.mpr ⟨by omega, hk⟩

private theorem dom_chain (n : ℕ) (r : ℕ → ℝ) (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j)
    (β : ℕ → ℤ → ℂ) (hβ : ∀ j ∈ Icc 1 n, ∀ h ∈ Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ∀ k ≤ n, ∀ m ∈ Icc (-9 : ℤ) 9, ‖chain β d0 k m‖ ≤ domV r k m.natAbs := by
  intro k
  induction k with
  | zero =>
    intro _ m _
    simp only [chain, d0, domV]
    by_cases hm : m = 0
    · subst hm
      simp
    · simp [hm]
  | succ k ih =>
    intro hk m _
    have hj : k + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    simp only [chain, domV]
    exact dom_T (r (k + 1)) (hr _ hj) (β (k + 1)) _ (hβ _ hj) _ (ih (by omega)) m

private theorem dom_energy (hM : MatrixBound) (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) :
    ∀ k ≤ n, ∑ i ∈ range 10, (Wq i : ℝ) * domV r k i ^ 2 ≤ ∏ j ∈ Icc 1 k, lam (r j) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [domV, Wq]
  | succ k ih =>
    intro hk
    have hj : k + 1 ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega)]
    calc ∑ i ∈ range 10, (Wq i : ℝ) * domV r (k + 1) i ^ 2
        ≤ lam (r (k + 1)) * ∑ i ∈ range 10, (Wq i : ℝ) * domV r k i ^ 2 :=
          hM _ (hr _ hj).1 (hr _ hj).2 _
      _ ≤ lam (r (k + 1)) * ∏ j ∈ Icc 1 k, lam (r j) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (dom_lam_nonneg _)
      _ = (∏ j ∈ Icc 1 k, lam (r j)) * lam (r (k + 1)) := mul_comm _ _

theorem chain_bound (hM : MatrixBound) (n : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) (β : ℕ → ℤ → ℂ)
    (hβ : ∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) :
    ‖chain β d0 n 0‖ ≤ Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Finset.Icc 1 n, r j ^ 2) := by
  have hr0 : ∀ j ∈ Icc 1 n, 0 ≤ r j := fun j hj => (hr j hj).1
  have h1 : ‖chain β d0 n 0‖ ≤ domV r n 0 :=
    dom_chain n r hr0 β hβ n le_rfl 0 (by simp)
  have h2 : domV r n 0 ^ 2 ≤ ∑ i ∈ range 10, (Wq i : ℝ) * domV r n i ^ 2 := by
    have h := Finset.single_le_sum (s := range 10) (f := fun i => (Wq i : ℝ) * domV r n i ^ 2)
      (fun i _ => mul_nonneg (Rat.cast_nonneg.mpr (Wq_nonneg i)) (sq_nonneg _))
      (Finset.mem_range.mpr (by norm_num : 0 < 10))
    simpa [Wq_zero] using h
  have e : ∏ j ∈ Icc 1 n, Real.exp (2 * (941 / 2500) * r j ^ 2) =
      Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Icc 1 n, r j ^ 2) ^ 2 := by
    rw [← Real.exp_sum, sq, ← Real.exp_add]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∏ j ∈ Icc 1 n, lam (r j) ≤
      Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Icc 1 n, r j ^ 2) ^ 2 :=
    (Finset.prod_le_prod₀ (fun _ _ => dom_lam_nonneg _) (fun _ _ => lam_le_exp _)).trans e.le
  have h5 := (h2.trans (dom_energy hM n r hr n le_rfl)).trans h4
  exact h1.trans ((sq_le_sq₀ (domV_nonneg n r hr0 n le_rfl 0) (Real.exp_pos _).le).mp h5)

end GBLin.Pressure

end

/- PressureAssemble -/
section

/-! Conditional assembly of the pressure bound for nonstationary binary powers.

The pointwise Taylor majorant `exp (Re (s * ph x)) ≤ TB s x`, the identification of
`TB s` with a trigonometric polynomial `E (beta s)`, the integral identity for products of
such polynomials at the frequencies `2 ^ j` (the transfer `chain`), and the norm bound for
the chain combine into

`∫ t in 0..1, exp (∑ j ∈ Icc 1 n, Re (s j * ph (2 ^ j * t))) ≤ exp (κ * ∑ j ∈ Icc 1 n, ‖s j‖ ^ 2)`

with `κ = 941 / 2500`, for `‖s j‖ ≤ 4 / 3`. -/

namespace GBLin.Pressure

open Finset

private theorem pa_ph_continuous : Continuous GBLin.ph := by
  unfold GBLin.ph
  fun_prop

private theorem pa_TB_continuous (s : ℂ) : Continuous (fun x : ℝ => TB s x) := by
  unfold TB GBLin.ph
  fun_prop

theorem mgf_of_parts
    (hexp : ∀ (s : ℂ) (x : ℝ), ‖s‖ ≤ 4 / 3 → Real.exp ((s * GBLin.ph x).re) ≤ TB s x)
    (beta : ℂ → ℤ → ℂ)
    (hTB : ∀ (s : ℂ) (x : ℝ), ((TB s x : ℝ) : ℂ) = E (beta s) x)
    (hbeta : ∀ (s : ℂ) (h : ℤ), ‖beta s h‖ ≤ bR h ‖s‖)
    (hint : ∀ (n : ℕ) (β : ℕ → ℤ → ℂ),
      ∫ t in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, E (β j) (((2 ^ j : ℕ) : ℝ) * t) = chain β d0 n 0)
    (hchain : ∀ (n : ℕ) (r : ℕ → ℝ), (∀ j ∈ Finset.Icc 1 n, 0 ≤ r j ∧ r j ≤ 4 / 3) →
      ∀ (β : ℕ → ℤ → ℂ), (∀ j ∈ Finset.Icc 1 n, ∀ h ∈ Finset.Icc (-9 : ℤ) 9, ‖β j h‖ ≤ bR h (r j)) →
      ‖chain β d0 n 0‖ ≤ Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Finset.Icc 1 n, r j ^ 2))
    (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Finset.Icc 1 n, ‖s j‖ ≤ 4 / 3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Finset.Icc 1 n, ‖s j‖ ^ 2) := by
  have hph := pa_ph_continuous
  have hF : Continuous (fun t : ℝ => ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t)) :=
    continuous_finsetProd _
      (fun j _ => (pa_TB_continuous (s j)).comp (continuous_const.mul continuous_id))
  have hG : Continuous (fun t : ℝ =>
      Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) :=
    Real.continuous_exp.comp (continuous_finsetSum _ (fun j _ =>
      Complex.continuous_re.comp
        (continuous_const.mul (hph.comp (continuous_const.mul continuous_id)))))
  have hmono :
      (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
        ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hG.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _) (fun t _ => ?_)
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) (fun j hj => hexp _ _ (hs j hj))
  have hIc : (((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ) =
      chain (fun j => beta (s j)) d0 n 0 := by
    rw [← intervalIntegral.integral_ofReal, ← hint n (fun j => beta (s j))]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [Complex.ofReal_prod]
    exact prod_congr rfl (fun j _ => hTB _ _)
  have hbound := hchain n (fun j => ‖s j‖) (fun j hj => ⟨norm_nonneg _, hs j hj⟩)
    (fun j => beta (s j)) (fun j _ h _ => hbeta (s j) h)
  calc _ ≤ ∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) := hmono
    _ ≤ ‖(((∫ t in (0:ℝ)..1, ∏ j ∈ Icc 1 n, TB (s j) (((2 ^ j : ℕ) : ℝ) * t) : ℝ)) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact le_abs_self _
    _ = ‖chain (fun j => beta (s j)) d0 n 0‖ := by rw [hIc]
    _ ≤ _ := hbound

end GBLin.Pressure

end

/- PressurePoly -/
section

/-! Evaluation lemmas for the computable little-endian polynomial operations of
`PressureComp`: `padd`, `psmul`, `pmul`, `drop`, the homogenised composition `hcomp`,
Pascal rows `pas`, and the Bernstein-basis coefficients `bern`
(`ev p t = ∑ₖ bernₖ tᵏ (1-t)^(N-k)`). -/

namespace GBLin.Pressure

theorem ev_padd (p q : List ℤ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q =>
      simp only [padd, ev, ih]
      push_cast
      ring

theorem ev_psmul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih =>
    simp only [psmul, ev, ih]
    push_cast
    ring

theorem ev_pmul (p q : List ℤ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul, ev]
    | cons b q =>
      have h0 : pmul (a :: p) (b :: q) =
          if a = 0 then 0 :: pmul p (b :: q) else padd (psmul a (b :: q)) (0 :: pmul p (b :: q)) :=
        rfl
      rw [h0]
      split_ifs with ha
      · simp only [ev, ih, ha]
        push_cast
        ring
      · simp only [ev_padd, ev_psmul, ev, ih]
        push_cast
        ring

theorem ev_drop (p : List ℤ) (m : ℕ) (h : (p.take m).all (fun x => x == 0) = true) (x : ℝ) :
    ev p x = x ^ m * ev (p.drop m) x := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    cases p with
    | nil => simp [ev]
    | cons a p =>
      simp only [List.take_succ_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨ha, hp⟩ := h
      simp only [ev, List.drop_succ_cons, ha, ih p hp]
      push_cast
      ring

theorem ev_hcomp (e a d : ℤ) (he : e ≠ 0) (N : ℕ) (p : List ℤ) (hp : p.length ≤ N + 1) (t : ℝ) :
    ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e) := by
  have he' : (e : ℝ) ≠ 0 := Int.cast_ne_zero.mpr he
  induction p generalizing N with
  | nil => simp [hcomp, ev]
  | cons c p ih =>
    simp only [hcomp, ev_padd, ev_pmul]
    cases N with
    | zero =>
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hp; omega)
      subst hp0
      simp only [hcomp, ev]
      push_cast
      ring
    | succ M =>
      rw [Nat.add_sub_cancel, ih M (by simp only [List.length_cons] at hp; omega)]
      simp only [ev]
      field_simp
      push_cast
      ring

private theorem poly_zipWith_add_getD : ∀ (l1 l2 : List ℕ), l1.length = l2.length → ∀ k : ℕ,
    (List.zipWith (· + ·) l1 l2).getD k 0 = l1.getD k 0 + l2.getD k 0
  | [], [], _, k => by simp
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: l1, b :: l2, _, 0 => by simp
  | _ :: l1, _ :: l2, h, k + 1 => by
      simp only [List.zipWith_cons_cons, List.getD_cons_succ]
      exact poly_zipWith_add_getD l1 l2 (by simpa using h) k

private theorem poly_append_zero_getD : ∀ (l : List ℕ) (k : ℕ), (l ++ [0]).getD k 0 = l.getD k 0
  | [], 0 => by simp
  | [], k + 1 => by simp
  | _ :: _, 0 => by simp
  | _ :: l, k + 1 => by
      simp only [List.cons_append, List.getD_cons_succ]
      exact poly_append_zero_getD l k

theorem pas_getD (n k : ℕ) : (pas n).getD k 0 = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [pas]
  | succ n ih =>
    rw [pas, poly_zipWith_add_getD _ _ (by simp), poly_append_zero_getD]
    cases k with
    | zero => simp only [List.getD_cons_zero, ih, Nat.choose_zero_right, zero_add]
    | succ k => rw [List.getD_cons_succ, ih, ih, Nat.choose_succ_succ]

private theorem poly_ev_eq_sum_aux (p : List ℤ) (n : ℕ) (hp : p.length ≤ n) (x : ℝ) :
    ev p x = ∑ l ∈ Finset.range n, (p.getD l 0 : ℝ) * x ^ l := by
  induction p generalizing n with
  | nil => simp [ev]
  | cons c p ih =>
    obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by simp only [List.length_cons] at hp; omega⟩
    rw [Finset.sum_range_succ', ev, ih M (by simp only [List.length_cons] at hp; omega),
      Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring

theorem ev_eq_sum (p : List ℤ) (N : ℕ) (hp : p.length ≤ N + 1) (x : ℝ) :
    ev p x = ∑ l ∈ Finset.range (N + 1), (p.getD l 0 : ℝ) * x ^ l :=
  poly_ev_eq_sum_aux p (N + 1) hp x

private theorem poly_list_sum_range_map (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem poly_bern_getD (N : ℕ) (p : List ℤ) (k : ℕ) (hk : k < N + 1) :
    (bern N p).getD k 0 =
      ∑ l ∈ Finset.range (k + 1), (((N - l).choose (k - l) : ℕ) : ℤ) * p.getD l 0 := by
  rw [bern, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.getD_some]
  rw [poly_list_sum_range_map]
  simp only [pas_getD]

theorem ev_bern (N : ℕ) (p : List ℤ) (hp : p.length ≤ N + 1) (t : ℝ) :
    ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)) := by
  have h1 : ∀ k ∈ Finset.range (N + 1),
      ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)) =
        ∑ l ∈ Finset.range (k + 1),
          ((N - l).choose (k - l) : ℝ) * (p.getD l 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)) := by
    intro k hk
    rw [poly_bern_getD N p k (Finset.mem_range.mp hk)]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comm' (t' := Finset.range (N + 1)) (s' := fun l => Finset.Ico l (N + 1))
      (by intro k l; simp only [Finset.mem_range, Finset.mem_Ico]; omega),
    ev_eq_sum p N hp t]
  apply Finset.sum_congr rfl
  intro l hl
  have hlN : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [Finset.sum_Ico_eq_sum_range, show N + 1 - l = N - l + 1 by omega]
  have h3 : (t + (1 - t)) ^ (N - l) = 1 := by simp
  calc (p.getD l 0 : ℝ) * t ^ l = (p.getD l 0 : ℝ) * t ^ l * (t + (1 - t)) ^ (N - l) := by
        rw [h3, mul_one]
    _ = _ := by
      rw [add_pow, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ N - l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show l + j - l = j by omega, show N - (l + j) = N - l - j by omega, pow_add]
      ring

end GBLin.Pressure

end

/- PressurePSD -/
section

/-! Soundness of the fraction-free (Bareiss) positivity test `bpsd` of `PressureComp`:
for a symmetric integer matrix accepted by `bpsd`, the real quadratic form is nonnegative.
The proof completes the square on the first pivot `a = H 0 0`:
`a * yᵀ H y = (∑ⱼ H 0 j y j)^2 + p * zᵀ N z`, where `N = bstep n p H` and `z i = y (i + 1)`. -/

namespace GBLin.Pressure

/-- Semantic form of `symOK`. -/
private theorem psd_symOK_iff (n : ℕ) (H : List (List ℤ)) :
    symOK n H = true ↔ ∀ i j, i < n → j < n → mat H i j = mat H j i := by
  unfold symOK
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

/-- Semantic form of `bexact`. -/
private theorem psd_bexact_iff (n : ℕ) (p : ℤ) (H : List (List ℤ)) :
    bexact n p H = true ↔ ∀ i j, i < n → j < n →
      (mat H 0 0 * mat H (i + 1) (j + 1) - mat H (i + 1) 0 * mat H 0 (j + 1)) % p = 0 := by
  unfold bexact
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun h i j hi hj => h i hi j hj, fun h i hi j hj => h i j hi hj⟩

/-- Entries of one Bareiss step. -/
private theorem psd_mat_bstep (n : ℕ) (p : ℤ) (H : List (List ℤ)) {i j : ℕ} (hi : i < n)
    (hj : j < n) :
    mat (bstep n p H) i j =
      (mat H 0 0 * mat H (i + 1) (j + 1) - mat H (i + 1) 0 * mat H 0 (j + 1)) / p := by
  conv_lhs => unfold mat bstep
  simp [List.getElem?_range hi, List.getElem?_range hj]

/-- Completing the square on the first pivot (no symmetry needed). -/
private theorem psd_pivot_identity (n : ℕ) (H : List (List ℤ)) (y : ℕ → ℝ) :
    (mat H 0 0 : ℝ) * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (mat H i j : ℝ) * y i * y j =
      (∑ j ∈ Finset.range (n + 1), (mat H 0 j : ℝ) * y j) *
          (∑ i ∈ Finset.range (n + 1), (mat H i 0 : ℝ) * y i) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          ((mat H 0 0 : ℝ) * mat H (i + 1) (j + 1) - (mat H (i + 1) 0 : ℝ) * mat H 0 (j + 1)) *
            y (i + 1) * y (j + 1) := by
  have hB : ∑ j ∈ Finset.range n, (mat H 0 (j + 1) : ℝ) * y 0 * y (j + 1) =
      y 0 * ∑ j ∈ Finset.range n, (mat H 0 (j + 1) : ℝ) * y (j + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hC : ∑ i ∈ Finset.range n, (mat H (i + 1) 0 : ℝ) * y (i + 1) * y 0 =
      (∑ i ∈ Finset.range n, (mat H (i + 1) 0 : ℝ) * y (i + 1)) * y 0 := by
    rw [Finset.sum_mul]
  have hK : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((mat H 0 0 : ℝ) * mat H (i + 1) (j + 1) - (mat H (i + 1) 0 : ℝ) * mat H 0 (j + 1)) *
          y (i + 1) * y (j + 1) =
      (mat H 0 0 : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (mat H (i + 1) (j + 1) : ℝ) * y (i + 1) * y (j + 1) -
        (∑ i ∈ Finset.range n, (mat H (i + 1) 0 : ℝ) * y (i + 1)) *
          ∑ j ∈ Finset.range n, (mat H 0 (j + 1) : ℝ) * y (j + 1) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [Finset.sum_range_succ', Finset.sum_add_distrib]
  rw [hB, hC, hK]
  ring

/-- Main induction, with symmetry as a semantic hypothesis. -/
private theorem psd_aux (n : ℕ) : ∀ (p : ℤ) (H : List (List ℤ)), 0 < p →
    (∀ i j, i < n → j < n → mat H i j = mat H j i) → bpsd n p H = true → ∀ y : ℕ → ℝ,
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j := by
  induction n with
  | zero => intro _ _ _ _ _ _; simp
  | succ n ih =>
    intro p H hp hsym hb y
    simp only [bpsd, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨⟨ha, hex⟩, hrec⟩ := hb
    rw [psd_bexact_iff] at hex
    have hK : ∀ i j, i < n → j < n →
        mat (bstep n p H) i j * p =
          mat H 0 0 * mat H (i + 1) (j + 1) - mat H (i + 1) 0 * mat H 0 (j + 1) := by
      intro i j hi hj
      rw [psd_mat_bstep n p H hi hj]
      exact Int.ediv_mul_cancel_of_emod_eq_zero (hex i j hi hj)
    have hsymN : ∀ i j, i < n → j < n → mat (bstep n p H) i j = mat (bstep n p H) j i := by
      intro i j hi hj
      rw [psd_mat_bstep n p H hi hj, psd_mat_bstep n p H hj hi,
        hsym (i + 1) (j + 1) (by omega) (by omega), hsym (i + 1) 0 (by omega) (by omega),
        hsym (j + 1) 0 (by omega) (by omega), mul_comm (mat H 0 (j + 1))]
    have hQ : 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (mat (bstep n p H) i j : ℝ) * y (i + 1) * y (j + 1) :=
      ih (mat H 0 0) (bstep n p H) ha hsymN hrec (fun k => y (k + 1))
    have hKsum : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((mat H 0 0 : ℝ) * mat H (i + 1) (j + 1) - (mat H (i + 1) 0 : ℝ) * mat H 0 (j + 1)) *
          y (i + 1) * y (j + 1) =
        (p : ℝ) * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (mat (bstep n p H) i j : ℝ) * y (i + 1) * y (j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hi hj
      have hKr : (mat (bstep n p H) i j : ℝ) * p =
          (mat H 0 0 : ℝ) * mat H (i + 1) (j + 1) - (mat H (i + 1) 0 : ℝ) * mat H 0 (j + 1) := by
        exact_mod_cast hK i j hi hj
      rw [← hKr]
      ring
    have hLL : ∑ i ∈ Finset.range (n + 1), (mat H i 0 : ℝ) * y i =
        ∑ j ∈ Finset.range (n + 1), (mat H 0 j : ℝ) * y j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [hsym i 0 hi (Nat.succ_pos n)]
    have hpos : (0 : ℝ) < mat H 0 0 := by exact_mod_cast ha
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    refine nonneg_of_mul_nonneg_right ?_ hpos
    rw [psd_pivot_identity, hLL, hKsum]
    exact add_nonneg (mul_self_nonneg _) (mul_nonneg hp'.le hQ)

/-- Soundness of the Bareiss test `bpsd` for symmetric integer matrices. -/
theorem bpsd_sound (n : ℕ) (p : ℤ) (H : List (List ℤ)) (hp : 0 < p) (hs : symOK n H = true)
    (hb : bpsd n p H = true) (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j :=
  psd_aux n p H hp ((psd_symOK_iff n H).mp hs) hb y

end GBLin.Pressure

end

/- PressureQuad -/
section

/-! Quadratic-form identity for the integer certificate matrix `Qint` of `PressureComp`:
`∑ᵢⱼ Qint i j (r) vᵢ vⱼ = 5 Db² Dl (lam r ∑ Wᵢ vᵢ² - ∑ᵢ Wᵢ (∑ⱼ Mm r i j vⱼ)²)`.

The table `bnumL` is matched against `Db * bq` by a kernel computation, and the
polynomial list operations `padd`, `psmul`, `pmul` are evaluated by induction. -/

namespace GBLin.Pressure

open Finset

/-! ### Evaluation of the list operations -/

private theorem qd_ev_padd (p q : List ℤ) (x : ℝ) : ev (padd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [padd, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, ev]
    | cons b q => simp only [padd, ev, ih]; push_cast; ring

private theorem qd_ev_psmul (c : ℤ) (p : List ℤ) (x : ℝ) : ev (psmul c p) x = c * ev p x := by
  induction p with
  | nil => simp [psmul, ev]
  | cons a p ih => simp only [psmul, ev, ih]; push_cast; ring

private theorem qd_ev_pmul (p q : List ℤ) (x : ℝ) : ev (pmul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [pmul, ev]
  | cons a p ih =>
    cases q with
    | nil => simp [pmul, ev]
    | cons b q =>
      simp only [pmul]
      split_ifs with ha
      · simp only [ev, ih, ha]; push_cast; ring
      · rw [qd_ev_padd, qd_ev_psmul]; simp only [ev, ih]; push_cast; ring

/-- `ev` of a list of length at most `N` as a coefficient sum. -/
private theorem qd_ev_eq_sum (p : List ℤ) (x : ℝ) (N : ℕ) (hp : p.length ≤ N) :
    ev p x = ∑ k ∈ range N, ((p.getD k 0 : ℤ) : ℝ) * x ^ k := by
  induction p generalizing N with
  | nil => simp [ev]
  | cons a p ih =>
    cases N with
    | zero => simp at hp
    | succ N =>
      rw [Finset.sum_range_succ', ev, ih N (by simpa using hp), Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      ring

private theorem qd_foldr (F : ℕ → List ℤ) (x : ℝ) (n : ℕ) (init : List ℤ) :
    ev ((List.range n).foldr (fun h acc => padd (F h) acc) init) x =
      ∑ h ∈ range n, ev (F h) x + ev init x := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr_cons, List.foldr_nil, qd_ev_padd]
    ring

/-! ### Finite tables (kernel computation) -/

private theorem qd_table : ∀ n < 37, ∀ k < 11,
    (((bnumL.getD n []).getD k 0 : ℤ) : ℚ) = (Db : ℚ) * bq ((n : ℤ) - 9) k := by
  decide +kernel

private theorem qd_len : ∀ n < 37, (bnumL.getD n []).length ≤ 11 := by
  decide +kernel

private theorem qd_WintQ : ∀ h < 10, ((Wint.getD h 0 : ℤ) : ℚ) = 5 * Wq h := by
  decide +kernel

private theorem qd_WintR (h : ℕ) (hh : h < 10) : ((Wint.getD h 0 : ℤ) : ℝ) = 5 * (Wq h : ℝ) := by
  exact_mod_cast qd_WintQ h hh

/-! ### Rows, matrix entries and `lam` -/

private theorem qd_brow (h : ℤ) (h1 : -9 ≤ h) (h2 : h ≤ 27) (r : ℝ) :
    ev (brow h) r = (Db : ℝ) * bR h r := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n < 37 ∧ h = (n : ℤ) - 9 :=
    ⟨(h + 9).toNat, by omega, by omega⟩
  have hb : brow ((n : ℤ) - 9) = bnumL.getD n [] := by simp [brow]
  rw [hb, qd_ev_eq_sum _ r 11 (qd_len n hn), bR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hq : (((bnumL.getD n []).getD k 0 : ℤ) : ℝ) = (Db : ℝ) * (bq ((n : ℤ) - 9) k : ℝ) := by
    exact_mod_cast qd_table n hn k (Finset.mem_range.mp hk)
  rw [hq]
  ring

private theorem qd_Mint (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (Mint i j) r = (Db : ℝ) * Mm r i j := by
  unfold Mint Mm
  rw [qd_ev_padd, qd_brow _ (by omega) (by omega)]
  split_ifs with h0
  · rw [qd_brow _ (by omega) (by omega)]
    ring
  · simp [ev]

private theorem qd_lint (r : ℝ) : ev lintL r = (Dl : ℝ) * lam r := by
  simp only [lam, Finset.sum_range_succ, Finset.sum_range_zero, lintL, ev, Dl]
  norm_num [Nat.factorial]
  ring

/-- Entry formula for `Qint`. -/
private theorem qd_Qint (i j : ℕ) (hi : i < 10) (hj : j < 10) (r : ℝ) :
    ev (Qint i j) r = 5 * (Db : ℝ) ^ 2 * (Dl : ℝ) *
      ((if i = j then (Wq i : ℝ) * lam r else 0) -
        ∑ h ∈ range 10, (Wq h : ℝ) * Mm r h i * Mm r h j) := by
  have hs : ∑ h ∈ range 10, ev (psmul (Wint.getD h 0) (pmul (Mint h i) (Mint h j))) r =
      5 * (Db : ℝ) ^ 2 * ∑ h ∈ range 10, (Wq h : ℝ) * Mm r h i * Mm r h j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    have hh' := Finset.mem_range.mp hh
    rw [qd_ev_psmul, qd_ev_pmul, qd_Mint h i hh' hi, qd_Mint h j hh' hj, qd_WintR h hh']
    ring
  unfold Qint
  rw [qd_ev_padd, qd_ev_psmul, qd_foldr, hs]
  split_ifs with hij
  · rw [qd_ev_psmul, qd_lint]
    push_cast
    rw [qd_WintR i hi]
    simp only [ev]
    ring
  · simp only [ev]
    push_cast
    ring

/-! ### The quadratic form -/

private theorem qd_alg (A L : ℝ) (W v : ℕ → ℝ) (M Q : ℕ → ℕ → ℝ)
    (hQ : ∀ i ∈ range 10, ∀ j ∈ range 10,
      Q i j = A * ((if i = j then W i * L else 0) - ∑ h ∈ range 10, W h * M h i * M h j)) :
    ∑ i ∈ range 10, ∑ j ∈ range 10, Q i j * v i * v j =
      A * (L * ∑ i ∈ range 10, W i * v i ^ 2 -
        ∑ i ∈ range 10, W i * (∑ j ∈ range 10, M i j * v j) ^ 2) := by
  have e1 : ∑ i ∈ range 10, W i * (∑ j ∈ range 10, M i j * v j) ^ 2 =
      ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ h ∈ range 10, W h * M h i * M h j * v i * v j := by
    calc ∑ h ∈ range 10, W h * (∑ j ∈ range 10, M h j * v j) ^ 2
        = ∑ h ∈ range 10, ∑ i ∈ range 10, ∑ j ∈ range 10, W h * M h i * M h j * v i * v j := by
          apply Finset.sum_congr rfl
          intro h _
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ i ∈ range 10, ∑ h ∈ range 10, ∑ j ∈ range 10, W h * M h i * M h j * v i * v j :=
          Finset.sum_comm
      _ = ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ h ∈ range 10, W h * M h i * M h j * v i * v j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
  have e2 : L * ∑ i ∈ range 10, W i * v i ^ 2 =
      ∑ i ∈ range 10, ∑ j ∈ range 10, (if i = j then W i * L * v i * v j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_ite_eq_of_mem _ _ _ hi]
    ring
  rw [e1, e2, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hQ i hi j hj, ← Finset.sum_mul, ← Finset.sum_mul]
  split_ifs <;> ring

theorem quad_identity (r : ℝ) (v : ℕ → ℝ) :
    ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ev (Qint i j) r * v i * v j =
      5 * (Db : ℝ) ^ 2 * Dl * (lam r * ∑ i ∈ Finset.range 10, (Wq i : ℝ) * v i ^ 2 -
        ∑ i ∈ Finset.range 10, (Wq i : ℝ) * (∑ j ∈ Finset.range 10, Mm r i j * v j) ^ 2) :=
  qd_alg _ _ (fun i => (Wq i : ℝ)) v (fun i j => Mm r i j) (fun i j => ev (Qint i j) r)
    (fun i hi j hj => qd_Qint i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) r)

end GBLin.Pressure

end

/- PressureCert -/
section

/-! Assembly of the finite matrix certificate (2) of round29 `pressure.md`.

The kernel checks of `PressureKernel` (`globalOK_eq`, `intervalOK_0`, `intervalOK_4`,
`intervalOK_6`, `intervalOK_7`) cover `6 r ∈ [0,4] ∪ [4,6] ∪ [6,7] ∪ [7,8]`.  On each piece,
`r = (a + d t) / 6` with `t ∈ [0,1]`; the Bernstein-type expansion in `t^k (1-t)^(20-k)`
has positive semidefinite coefficient matrices, so the quadratic form of `Qt` is
nonnegative.  Dropping the factor `r` from row and column `0` and the identity `hquad`
then give `MatrixBound`.  The polynomial identities are taken as hypotheses. -/

namespace GBLin.Pressure

open Finset

private theorem pc_mat_kmat (a d : ℤ) (k i j : ℕ) (hi : i < 10) (hj : j < 10) :
    mat (kmat (cmat a d) k) i j = (bern 20 (cpoly a d i j)).getD k 0 := by
  simp only [mat, kmat, cmat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range hj, Option.map_some, Option.getD_some]

private theorem pc_global (hG : globalOK = true) (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    ((Qint i j).take (offs i j)).all (fun x => x == 0) = true ∧ (Qt i j).length ≤ 21 := by
  unfold globalOK at hG
  have h := List.all_eq_true.mp (List.all_eq_true.mp hG i (List.mem_range.mpr hi)) j
    (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem pc_interval
    (hC : ∀ (e a d : ℤ), e ≠ 0 → ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 →
      ∀ t : ℝ, ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e))
    (hB : ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 → ∀ t : ℝ,
      ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)))
    (hP : ∀ (n : ℕ) (p : ℤ) (H : List (List ℤ)), 0 < p → symOK n H = true → bpsd n p H = true →
      ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j)
    (hL : ∀ i j : ℕ, i < 10 → j < 10 → (Qt i j).length ≤ 21)
    (a d : ℤ) (hOK : intervalOK a d = true) (hd : 0 < d) (r : ℝ)
    (h1 : (a : ℝ) ≤ 6 * r) (h2 : 6 * r ≤ a + d) (y : ℕ → ℝ) :
    0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qt i j) r * y i * y j := by
  unfold intervalOK at hOK
  rw [Bool.and_eq_true] at hOK
  obtain ⟨hOK1, hOK2⟩ := hOK
  have hlc : ∀ i j : ℕ, i < 10 → j < 10 → (cpoly a d i j).length ≤ 21 := by
    intro i j hi hj
    have h := List.all_eq_true.mp (List.all_eq_true.mp hOK1 i (List.mem_range.mpr hi)) j
      (List.mem_range.mpr hj)
    simp only [decide_eq_true_eq] at h
    exact h
  have hk : ∀ k : ℕ, k < 21 →
      symOK 10 (kmat (cmat a d) k) = true ∧ bpsd 10 1 (kmat (cmat a d) k) = true := by
    intro k hk
    have h := List.all_eq_true.mp hOK2 k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true] at h
    exact h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (6 * r - a) / d := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hd'.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one₀ hd']; linarith
  have hr : ((a : ℝ) + d * t) / 6 = r := by
    rw [ht, mul_div_cancel₀ _ hdne]; ring
  have key : ∀ i ∈ range 10, ∀ j ∈ range 10, (6 : ℝ) ^ 20 * ev (Qt i j) r =
      ∑ k ∈ range 21, ((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * (t ^ k * (1 - t) ^ (20 - k)) := by
    intro i hi j hj
    rw [mem_range] at hi hj
    have e1 := hC 6 a d (by norm_num) 20 (Qt i j) (hL i j hi hj) t
    have e2 := hB 20 (cpoly a d i j) (hlc i j hi hj) t
    have h6 : ((6 : ℤ) : ℝ) = 6 := by norm_num
    rw [h6, hr] at e1
    rw [← e1, show ev (hcomp 6 a d 20 (Qt i j)) t = ev (cpoly a d i j) t from rfl, e2]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pc_mat_kmat a d k i j hi hj]
  have hsum : (6 : ℝ) ^ 20 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qt i j) r * y i * y j =
      ∑ k ∈ range 21, (t ^ k * (1 - t) ^ (20 - k)) *
        ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * y i * y j := by
    calc (6 : ℝ) ^ 20 * ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qt i j) r * y i * y j
        = ∑ i ∈ range 10, ∑ j ∈ range 10, ∑ k ∈ range 21,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * y i * y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [show (6 : ℝ) ^ 20 * (ev (Qt i j) r * y i * y j) =
            ((6 : ℝ) ^ 20 * ev (Qt i j) r) * (y i * y j) by ring, key i hi j hj, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => by ring)
      _ = ∑ i ∈ range 10, ∑ k ∈ range 21, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ k ∈ range 21, ∑ i ∈ range 10, ∑ j ∈ range 10,
            (t ^ k * (1 - t) ^ (20 - k)) *
              (((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * y i * y j) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
  have hpos : 0 ≤ ∑ k ∈ range 21, (t ^ k * (1 - t) ^ (20 - k)) *
      ∑ i ∈ range 10, ∑ j ∈ range 10, ((mat (kmat (cmat a d) k) i j : ℤ) : ℝ) * y i * y j := by
    refine Finset.sum_nonneg (fun k hk' => mul_nonneg
      (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)) ?_)
    obtain ⟨hs, hb⟩ := hk k (mem_range.mp hk')
    exact hP 10 1 _ one_pos hs hb y
  rw [← hsum] at hpos
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hpos

private theorem pc_core (hG : globalOK = true) (h0 : intervalOK 0 4 = true)
    (h4 : intervalOK 4 2 = true) (h6 : intervalOK 6 1 = true) (h7 : intervalOK 7 1 = true)
    (hdrop : ∀ (p : List ℤ) (m : ℕ), (p.take m).all (fun x => x == 0) = true →
      ∀ x : ℝ, ev p x = x ^ m * ev (p.drop m) x)
    (hC : ∀ (e a d : ℤ), e ≠ 0 → ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 →
      ∀ t : ℝ, ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e))
    (hB : ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 → ∀ t : ℝ,
      ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)))
    (hP : ∀ (n : ℕ) (p : ℤ) (H : List (List ℤ)), 0 < p → symOK n H = true → bpsd n p H = true →
      ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j)
    (hquad : ∀ (r : ℝ) (v : ℕ → ℝ),
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ev (Qint i j) r * v i * v j =
        5 * (Db : ℝ) ^ 2 * Dl * (lam r * ∑ i ∈ Finset.range 10, (Wq i : ℝ) * v i ^ 2 -
          ∑ i ∈ Finset.range 10, (Wq i : ℝ) * (∑ j ∈ Finset.range 10, Mm r i j * v j) ^ 2)) :
    MatrixBound := by
  intro r hr0 hr1 v
  have hL : ∀ i j : ℕ, i < 10 → j < 10 → (Qt i j).length ≤ 21 :=
    fun i j hi hj => (pc_global hG i j hi hj).2
  have hcov : ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qt i j) r * y i * y j := by
    intro y
    rcases le_total (6 * r) 4 with h | h
    · exact pc_interval hC hB hP hL 0 4 h0 (by norm_num) r (by push_cast; linarith)
        (by push_cast; linarith) y
    rcases le_total (6 * r) 6 with h' | h'
    · exact pc_interval hC hB hP hL 4 2 h4 (by norm_num) r (by push_cast; linarith)
        (by push_cast; linarith) y
    rcases le_total (6 * r) 7 with h'' | h''
    · exact pc_interval hC hB hP hL 6 1 h6 (by norm_num) r (by push_cast; linarith)
        (by push_cast; linarith) y
    · exact pc_interval hC hB hP hL 7 1 h7 (by norm_num) r (by push_cast; linarith)
        (by push_cast; linarith) y
  have hQ : ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qint i j) r * v i * v j =
      ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qt i j) r * ((if i = 0 then r else 1) * v i) *
        ((if j = 0 then r else 1) * v j) := by
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
    rw [mem_range] at hi hj
    rw [hdrop (Qint i j) (offs i j) (pc_global hG i j hi hj).1 r]
    show r ^ offs i j * ev (Qt i j) r * v i * v j = _
    unfold offs
    split_ifs <;> ring
  have hnn : 0 ≤ ∑ i ∈ range 10, ∑ j ∈ range 10, ev (Qint i j) r * v i * v j := by
    rw [hQ]; exact hcov _
  rw [hquad r v] at hnn
  have hS : (0 : ℝ) < 5 * (Db : ℝ) ^ 2 * Dl := by norm_num [Db, Dl]
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hS).mp hnn)

/-- `MatrixBound` from the polynomial identities and the kernel certificate. -/
theorem matrixBound_of
    (hdrop : ∀ (p : List ℤ) (m : ℕ), (p.take m).all (fun x => x == 0) = true →
      ∀ x : ℝ, ev p x = x ^ m * ev (p.drop m) x)
    (hcomp : ∀ (e a d : ℤ), e ≠ 0 → ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 →
      ∀ t : ℝ, ev (hcomp e a d N p) t = (e : ℝ) ^ N * ev p ((a + d * t) / e))
    (hbern : ∀ (N : ℕ) (p : List ℤ), p.length ≤ N + 1 → ∀ t : ℝ,
      ev p t = ∑ k ∈ Finset.range (N + 1), ((bern N p).getD k 0 : ℝ) * (t ^ k * (1 - t) ^ (N - k)))
    (hpsd : ∀ (n : ℕ) (p : ℤ) (H : List (List ℤ)), 0 < p → symOK n H = true → bpsd n p H = true →
      ∀ y : ℕ → ℝ, 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (mat H i j : ℝ) * y i * y j)
    (hquad : ∀ (r : ℝ) (v : ℕ → ℝ),
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ev (Qint i j) r * v i * v j =
        5 * (Db : ℝ) ^ 2 * Dl * (lam r * ∑ i ∈ Finset.range 10, (Wq i : ℝ) * v i ^ 2 -
          ∑ i ∈ Finset.range 10, (Wq i : ℝ) * (∑ j ∈ Finset.range 10, Mm r i j * v j) ^ 2)) :
    MatrixBound :=
  pc_core globalOK_eq intervalOK_0 intervalOK_4 intervalOK_6 intervalOK_7
    hdrop hcomp hbern hpsd hquad

end GBLin.Pressure

end

/- PressureMain -/
section

/-! Pressure bound (1) of round29 `pressure.md` for nonstationary binary powers:
for complex `s j` with `‖s j‖ ≤ 4/3`,
`∫₀¹ exp (∑_{j=1}^n Re (s j * e(2^j t))) dt ≤ exp (κ ∑ ‖s j‖²)` with `κ = 941/2500`.

`mgf_of_matrixBound` is the analytic reduction to the finite matrix inequality (2)
(`MatrixBound`); `matrixBound` is the finite certificate, checked in the kernel
(`PressureKernel`, adapted from `pressure.py` run with `.3764`). -/

namespace GBLin.Pressure

/-- The finite matrix inequality (2) on `[0, 4/3]`. -/
theorem matrixBound : MatrixBound :=
  matrixBound_of ev_drop ev_hcomp ev_bern bpsd_sound quad_identity

/-- The pressure bound, conditional only on the finite matrix inequality (2). -/
theorem mgf_of_matrixBound (hM : MatrixBound) (n : ℕ) (s : ℕ → ℂ)
    (hs : ∀ j ∈ Finset.Icc 1 n, ‖s j‖ ≤ 4 / 3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Finset.Icc 1 n, ‖s j‖ ^ 2) :=
  mgf_of_parts exp_re_le_TB beta TB_eq_E norm_beta_le integral_prod_E (chain_bound hM) n s hs

/-- Pressure bound (1): `∫₀¹ exp (∑ Re (s j e(2^j t))) dt ≤ exp ((941/2500) ∑ ‖s j‖²)`. -/
theorem mgf (n : ℕ) (s : ℕ → ℂ) (hs : ∀ j ∈ Finset.Icc 1 n, ‖s j‖ ≤ 4 / 3) :
    (∫ t in (0:ℝ)..1, Real.exp (∑ j ∈ Finset.Icc 1 n, (s j * GBLin.ph (((2 ^ j : ℕ) : ℝ) * t)).re)) ≤
      Real.exp ((941 / 2500 : ℝ) * ∑ j ∈ Finset.Icc 1 n, ‖s j‖ ^ 2) :=
  mgf_of_matrixBound matrixBound n s hs

end GBLin.Pressure

end
