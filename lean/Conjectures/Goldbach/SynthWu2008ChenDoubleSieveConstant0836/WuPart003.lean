import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.PntQualitative

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLWeakStripDerivative

open Complex Finset

namespace DirichletLWeakStripDerivative

variable {q : ℕ} [NeZero q]

omit [NeZero q] in

lemma character_norm_le_one (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖χ n‖ ≤ 1 := by
  exact DirichletCharacter.norm_le_one χ (n : ZMod q)

lemma sum_one_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∑ n ∈ range q, χ n = 0 := by
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        ∑ i : Fin (q + 1), χ (i : ℕ) =
            ∑ i : Fin (q + 1), χ ((ZMod.finEquiv (q + 1)) i) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          apply ZMod.val_injective
          rw [ZMod.val_natCast_of_lt i.isLt]
          rfl
        _ = ∑ a : ZMod (q + 1), χ a :=
          Equiv.sum_comp (ZMod.finEquiv (q + 1)).toEquiv χ
        _ = 0 := MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_aligned_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (k : ℕ) :
    ∑ i ∈ range q, χ (k * q + i) = 0 := by
  have hterm (i : ℕ) : χ (k * q + i) = χ i := by
    simp only [ZMod.natCast_self, mul_zero, zero_add]
  simpa only [hterm] using sum_one_period_eq_zero χ hχ

lemma sum_mul_period_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∀ k : ℕ, ∑ i ∈ range (k * q), χ i = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      simpa [Nat.add_comm] using sum_aligned_period_eq_zero χ hχ k

lemma norm_sum_range_character_le_modulus (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ range N, χ n‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have hN : N = (N / q) * q + N % q := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod N q).symm
  rw [hN, sum_range_add, sum_mul_period_eq_zero χ hχ, zero_add]
  have hshift (i : ℕ) : χ (((N / q) * q + i : ℕ)) = χ i := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  simp_rw [hshift]
  calc
    ‖∑ i ∈ range (N % q), χ i‖ ≤ ∑ i ∈ range (N % q), ‖χ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (N % q), (1 : ℝ) := sum_le_sum fun i _ => character_norm_le_one χ i
    _ = ((N % q : ℕ) : ℝ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.le_of_lt (Nat.mod_lt N hq))

omit [NeZero q] in

lemma abel_Ico (χ : DirichletCharacter ℂ q) (f : ℕ → ℂ) {m n : ℕ} (hmn : m < n) :
    ∑ i ∈ Ico m n, f i * χ i =
      f (n - 1) * (∑ i ∈ range n, χ i) - f m * (∑ i ∈ range m, χ i) -
        ∑ i ∈ Ico m (n - 1), (f (i + 1) - f i) * (∑ j ∈ range (i + 1), χ j) := by
  simpa only [smul_eq_mul] using Finset.sum_Ico_by_parts f (fun i : ℕ => χ i) hmn

omit [NeZero q] in

lemma dirichlet_cpow_abel_Ico (χ : DirichletCharacter ℂ q) (s : ℂ) {m n : ℕ}
    (hmn : m < n) :
    ∑ k ∈ Ico m n, (k : ℂ) ^ (-s) * χ k =
      (n - 1 : ℕ) ^ (-s) * (∑ k ∈ range n, χ k) -
        (m : ℂ) ^ (-s) * (∑ k ∈ range m, χ k) -
        ∑ k ∈ Ico m (n - 1),
          (((k + 1 : ℕ) : ℂ) ^ (-s) - (k : ℂ) ^ (-s)) *
            (∑ j ∈ range (k + 1), χ j) := by
  exact abel_Ico χ (fun k : ℕ => (k : ℂ) ^ (-s)) hmn

end DirichletLWeakStripDerivative

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLAbelWeightVariation

open Complex Finset Set MeasureTheory

namespace DirichletLAbelWeightVariation

noncomputable def cpowWeight (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)

noncomputable def cpowWeightDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (-s) * (x : ℂ) ^ (-s - 1)

lemma hasDerivAt_cpowWeight (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cpowWeight s) (cpowWeightDeriv s x) x := by
  have h := (@HasDerivAt.cpow_const _ _ _ (-s) (hasDerivAt_id (x : ℂ))
    (Or.inl (by simpa [Complex.slitPlane] using hx))).comp_ofReal
  convert! h using 1; simp [cpowWeightDeriv]

lemma norm_cpowWeightDeriv (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖cpowWeightDeriv s x‖ = ‖s‖ * x ^ (-s.re - 1) := by
  rw [cpowWeightDeriv, norm_mul, norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

lemma norm_cpowWeight_succ_sub_le_integral (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hkle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hpos : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hkle] at hx
    exact hk0.trans_le hx.1
  have hder : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (cpowWeight s) (cpowWeightDeriv s x) x :=
    fun x hx => hasDerivAt_cpowWeight s (hpos x hx)
  have heq : cpowWeightDeriv s = fun x => (-s) * cpowWeight (s + 1) x := by
    funext x
    unfold cpowWeightDeriv cpowWeight
    rw [show -(s + 1) = -s - 1 by ring]
  have hcont : ContinuousOn (cpowWeightDeriv s) (uIcc (k : ℝ) (k + 1 : ℝ)) := by
    intro x hx
    rw [heq]
    exact (continuousAt_const.mul
      (hasDerivAt_cpowWeight (s + 1) (hpos x hx)).continuousAt).continuousWithinAt
  have hint : IntervalIntegrable (cpowWeightDeriv s) volume (k : ℝ) (k + 1 : ℝ) :=
    hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  calc
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ =
        ‖∫ x in (k : ℝ)..(k + 1 : ℝ), cpowWeightDeriv s x‖ := by rw [hFTC]
    _ ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖cpowWeightDeriv s x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hkle
    _ = ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) := by
      apply intervalIntegral.integral_congr
      intro x hx
      change ‖cpowWeightDeriv s x‖ = ‖s‖ * x ^ (-s.re - 1)
      exact norm_cpowWeightDeriv s (hpos x hx)

lemma norm_cpowWeight_succ_sub_le (s : ℂ) (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  calc
    ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
        ∫ x in (k : ℝ)..(k + 1 : ℝ), ‖s‖ * x ^ (-s.re - 1) :=
      norm_cpowWeight_succ_sub_le_integral s hk
    _ = ‖s‖ * (((k + 1 : ℝ) ^ (-s.re) - (k : ℝ) ^ (-s.re)) / (-s.re)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow]
      · congr 1
        ring
      · right
        constructor
        · linarith
        · rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k)]
          exact fun h0 => (not_le_of_gt hk0) h0.1
    _ = (‖s‖ / s.re) * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
      field_simp
      ring

lemma sum_norm_cpowWeight_sub_le_sub (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * ((m : ℝ) ^ (-s.re) - (n : ℝ) ^ (-s.re)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      calc
        _ ≤ (‖s‖ / s.re) * ((m : ℝ) ^ (-s.re) - (n : ℝ) ^ (-s.re)) +
            (‖s‖ / s.re) * ((n : ℝ) ^ (-s.re) - (n + 1 : ℝ) ^ (-s.re)) := by
          exact add_le_add ih (norm_cpowWeight_succ_sub_le s hs (hm.trans hmn))
        _ = _ := by
          norm_num [Nat.cast_add, Nat.cast_one, add_comm]
          ring

lemma sum_norm_cpowWeight_sub_le (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖cpowWeight s (k + 1) - cpowWeight s k‖ ≤
      (‖s‖ / s.re) * (m : ℝ) ^ (-s.re) := by
  refine (sum_norm_cpowWeight_sub_le_sub s hs hm hmn).trans ?_
  have hc : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have hn : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
  nlinarith

noncomputable def logCpowWeight (s : ℂ) (x : ℝ) : ℂ :=
  -(Real.log x : ℂ) * cpowWeight s x

noncomputable def logCpowWeightDeriv (s : ℂ) (x : ℝ) : ℂ :=
  (s * (Real.log x : ℂ) - 1) * (x : ℂ) ^ (-s - 1)

lemma hasDerivAt_logCpowWeight (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logCpowWeight s) (logCpowWeightDeriv s x) x := by
  have hlog : HasDerivAt (fun y : ℝ => (Real.log y : ℂ)) ((x : ℂ)⁻¹) x := by
    simpa [Complex.ofReal_inv] using (Real.hasDerivAt_log hx.ne').ofReal_comp
  have hpow := hasDerivAt_cpowWeight s hx
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hmul : (x⁻¹ : ℂ) * cpowWeight s x = (x : ℂ) ^ (-s - 1) := by
    rw [← Complex.cpow_neg_one]
    unfold cpowWeight
    rw [← Complex.cpow_add _ _ hxC]
    congr 1
    ring
  have hderiv :
      -((x : ℂ)⁻¹) * cpowWeight s x +
          (-(Real.log x : ℂ)) * cpowWeightDeriv s x =
        logCpowWeightDeriv s x := by
    change -((x : ℂ)⁻¹) * cpowWeight s x +
        (-(Real.log x : ℂ)) * ((-s) * (x : ℂ) ^ (-s - 1)) =
      (s * (Real.log x : ℂ) - 1) * (x : ℂ) ^ (-s - 1)
    rw [show -((x : ℂ)⁻¹) * cpowWeight s x =
      -(((x : ℂ)⁻¹) * cpowWeight s x) by ring, hmul]
    ring
  change HasDerivAt
    (fun y : ℝ => -(Real.log y : ℂ) * cpowWeight s y)
    (logCpowWeightDeriv s x) x
  rw [← hderiv]
  exact hlog.neg.mul hpow

lemma norm_logCpowWeightDeriv_le (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖logCpowWeightDeriv s x‖ ≤
      (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [logCpowWeightDeriv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [neg_re, sub_re, one_re]
  have hc : ‖s * (Real.log x : ℂ) - 1‖ ≤ ‖s‖ * Real.log x + 1 := by
    calc
      _ ≤ ‖s * (Real.log x : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ * Real.log x + 1 := by
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hlog, norm_one]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)

noncomputable def logVariationBudget (s : ℂ) (x : ℝ) : ℝ :=
  x ^ (-s.re) *
    (1 / s.re + ‖s‖ * (Real.log x / s.re + 1 / s.re ^ 2))

lemma hasDerivAt_logVariationBudget (s : ℂ) (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logVariationBudget s)
      (-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x := by
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := -s.re) (Or.inl hx.ne')
  have hl := Real.hasDerivAt_log hx.ne'
  have ha : HasDerivAt
      (fun y : ℝ => 1 / s.re + ‖s‖ * (Real.log y / s.re + 1 / s.re ^ 2))
      (‖s‖ * (x⁻¹ / s.re)) x := by
    convert ((hl.div_const s.re).add_const (1 / s.re ^ 2)).const_mul ‖s‖ |>.const_add
      (1 / s.re) using 1
  have hxp : x * x ^ (-s.re - 1) = x ^ (-s.re) := by
    calc
      x * x ^ (-s.re - 1) = x ^ (-s.re - 1) * x := mul_comm _ _
      _ = x ^ (-s.re - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ ((-s.re - 1) + 1) := (Real.rpow_add hx _ _).symm
      _ = x ^ (-s.re) := by ring_nf
  have hderiv :
      -s.re * x ^ (-s.re - 1) *
          (1 / s.re + ‖s‖ * (Real.log x / s.re + 1 / s.re ^ 2)) +
        x ^ (-s.re) * (‖s‖ * (x⁻¹ / s.re)) =
      -(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
    rw [← hxp]
    field_simp [hs.ne', hx.ne']
    ring
  change HasDerivAt
    (fun y : ℝ => y ^ (-s.re) *
      (1 / s.re + ‖s‖ * (Real.log y / s.re + 1 / s.re ^ 2)))
    (-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x
  rw [← hderiv]
  exact hp.mul ha

lemma norm_logCpowWeight_succ_sub_le (s : ℂ) (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s k - logVariationBudget s (k + 1) := by
  have hkle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hone : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 1 ≤ x := by
    intro x hx
    rw [Set.uIcc_of_le hkle] at hx
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact hk1.trans hx.1
  have hpos : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ), 0 < x :=
    fun x hx => zero_lt_one.trans_le (hone x hx)
  have hder : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
      HasDerivAt (logCpowWeight s) (logCpowWeightDeriv s x) x :=
    fun x hx => hasDerivAt_logCpowWeight s (hpos x hx)
  have hint : IntervalIntegrable (logCpowWeightDeriv s) volume (k : ℝ) (k + 1 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have hlog := ((Real.hasDerivAt_log (hpos x hx).ne').ofReal_comp).continuousAt
    have hpow := (hasDerivAt_cpowWeight (s + 1) (hpos x hx)).continuousAt
    have heq : logCpowWeightDeriv s =
        fun y : ℝ => (s * (Real.log y : ℂ) - 1) * cpowWeight (s + 1) y := by
      funext y
      unfold logCpowWeightDeriv cpowWeight
      congr 1
      ring
    rw [heq]
    exact (((continuousAt_const.mul hlog).sub continuousAt_const).mul hpow).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hi : IntervalIntegrable
      (fun x : ℝ => (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1))
      volume (k : ℝ) (k + 1 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    exact ((continuousAt_const.add (continuousAt_const.mul
      (Real.hasDerivAt_log (hpos x hx).ne').continuousAt)).mul
      (Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')).continuousAt).continuousWithinAt
  have hmajor :
      ‖∫ x in (k : ℝ)..(k + 1 : ℝ), logCpowWeightDeriv s x‖ ≤
        ∫ x in (k : ℝ)..(k + 1 : ℝ),
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hkle).trans ?_
    apply intervalIntegral.integral_mono_on hkle
    · exact hint.norm
    · exact hi
    · intro x hx
      apply norm_logCpowWeightDeriv_le s
      apply hone x
      rwa [Set.uIcc_of_le hkle]
  have hprim :
      (∫ x in (k : ℝ)..(k + 1 : ℝ),
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) =
        logVariationBudget s k - logVariationBudget s (k + 1) := by
    have hd : ∀ x ∈ uIcc (k : ℝ) (k + 1 : ℝ),
        HasDerivAt (fun y => -logVariationBudget s y)
          ((1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) x := by
      intro x hx
      have hneg := (hasDerivAt_logVariationBudget s hs (hpos x hx)).neg
      have hderiv :
          (1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1) =
            -(-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1)) := by ring
      rw [hderiv]
      change HasDerivAt (-logVariationBudget s)
        (-(-(1 + ‖s‖ * Real.log x) * x ^ (-s.re - 1))) x
      exact hneg
    convert intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi using 1; ring
  rw [← hFTC]
  exact hmajor.trans_eq hprim

lemma sum_norm_logCpowWeight_sub_le_sub (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s m - logVariationBudget s n := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      rw [sum_Ico_succ_top hmn]
      calc
        _ ≤ (logVariationBudget s m - logVariationBudget s n) +
            (logVariationBudget s n - logVariationBudget s (n + 1)) := by
          exact add_le_add ih (norm_logCpowWeight_succ_sub_le s hs (hm.trans hmn))
        _ = _ := by
          norm_num [Nat.cast_add]

lemma sum_norm_logCpowWeight_sub_le (s : ℂ) (hs : 0 < s.re) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ k ∈ Ico m n, ‖logCpowWeight s (k + 1) - logCpowWeight s k‖ ≤
      logVariationBudget s m := by
  refine (sum_norm_logCpowWeight_sub_le_sub s hs hm hmn).trans ?_
  have hn : 0 ≤ logVariationBudget s n := by
    unfold logVariationBudget
    positivity
  linarith

end DirichletLAbelWeightVariation

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalValueSeries

open Complex Finset Filter Set

open scoped Topology

namespace DirichletLConditionalValueSeries

open DirichletLWeakStripDerivative DirichletLAbelWeightVariation

variable {q : ℕ} [NeZero q]

lemma character_nat_zero_of_ne_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ (0 : ℕ) = 0 := by
  have hq1 : q ≠ 1 := by
    intro h
    subst q
    exact hχ (Subsingleton.elim _ _)
  have hq0 : q ≠ 0 := NeZero.ne q
  let : Fact (1 < q) :=
    ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hq0, hq1⟩⟩
  simpa only [Nat.cast_zero] using
    (MulChar.map_nonunit χ (a := (0 : ZMod q)) not_isUnit_zero)

lemma cpowWeight_nat_eq (s : ℂ) (k : ℕ) :
    cpowWeight s k = (k : ℂ) ^ (-s) := by
  unfold cpowWeight
  norm_num

lemma norm_sum_Ico_cpowWeight_character_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ k ∈ Ico m n, cpowWeight s k * χ k‖ ≤
      q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
  have hab := dirichlet_cpow_abel_Ico χ s hmn
  simp_rw [← cpowWeight_nat_eq] at hab
  rw [hab]
  calc
    _ ≤ ‖cpowWeight s (n - 1 : ℕ) * (∑ k ∈ range n, χ k)‖ +
          ‖cpowWeight s m * (∑ k ∈ range m, χ k)‖ +
          ‖∑ k ∈ Ico m (n - 1),
            (cpowWeight s (k + 1 : ℕ) - cpowWeight s k) *
              (∑ j ∈ range (k + 1), χ j)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖cpowWeight s (n - 1 : ℕ)‖ * q + ‖cpowWeight s m‖ * q +
          ∑ k ∈ Ico m (n - 1),
            (‖cpowWeight s (k + 1 : ℕ) - cpowWeight s k‖ * q) := by
      gcongr
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ n
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ m
      · refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ (k + 1)
    _ = q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          ∑ k ∈ Ico m (n - 1),
            ‖cpowWeight s (k + 1 : ℕ) - cpowWeight s k‖) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
      gcongr
      simpa only [Nat.pred_eq_sub_one, Nat.cast_add, Nat.cast_one] using
        sum_norm_cpowWeight_sub_le s hs hm (Nat.le_pred_of_lt hmn)

lemma tendsto_norm_cpowWeight_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖cpowWeight s n‖) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hs
  have hn := hp.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ => ‖cpowWeight s n‖) =ᶠ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (-s.re)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    rw [cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  exact (tendsto_congr' heq).2 hn

lemma tendsto_cpowVariationBudget_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => (‖s‖ / s.re) * (n : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
  simpa using (((tendsto_rpow_neg_atTop hs).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (‖s‖ / s.re))

lemma cauchySeq_sum_range_cpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    CauchySeq (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let δ : ℝ := ε / (3 * q)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hq)
  have he := (tendsto_norm_cpowWeight_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  have hb := (tendsto_cpowVariationBudget_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  rw [eventually_atTop] at he hb
  rcases he with ⟨Ne, hNe⟩
  rcases hb with ⟨Nb, hNb⟩

  have hdist (m n : ℕ) (hm : max 1 (max Ne Nb) ≤ m) (hmn : m < n) :
      dist (∑ k ∈ range m, cpowWeight s k * χ k)
        (∑ k ∈ range n, cpowWeight s k * χ k) < ε := by
    have hm1 : 1 ≤ m := (le_max_left 1 (max Ne Nb)).trans hm
    have hmE : Ne ≤ m := (le_max_of_le_right (le_max_left Ne Nb)).trans hm
    have hmB : Nb ≤ m := (le_max_of_le_right (le_max_right Ne Nb)).trans hm
    have hgm : ‖cpowWeight s m‖ < δ := by
      simpa [Real.dist_eq] using hNe m hmE
    have hbm : (‖s‖ / s.re) * (m : ℝ) ^ (-s.re) < δ := by
      have := hNb m hmB
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have hpredE : Ne ≤ n - 1 := hmE.trans (Nat.le_pred_of_lt hmn)
    have hgpred : ‖cpowWeight s (n - 1 : ℕ)‖ < δ := by
      simpa [Real.dist_eq] using hNe (n - 1) hpredE
    rw [dist_eq, ← norm_neg, neg_sub, ← Finset.sum_Ico_eq_sub _ hmn.le]
    calc
      _ ≤ q * (‖cpowWeight s (n - 1 : ℕ)‖ + ‖cpowWeight s m‖ +
          (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) :=
        norm_sum_Ico_cpowWeight_character_le χ hχ s hs hm1 hmn
      _ < q * (δ + δ + δ) :=
        mul_lt_mul_of_pos_left (by linarith only [hgpred, hgm, hbm]) hq
      _ = ε := by dsimp [δ]; field_simp; ring
  refine ⟨max 1 (max Ne Nb), ?_⟩
  intro m hm n hn
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact hdist m n hm hmn
  · simp [hε]
  · simpa only [dist_comm] using hdist n m hn hnm

lemma exists_tendsto_sum_range_cpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ∃ L : ℂ, Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k)
      atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_sum_range_cpowWeight_character χ hχ s hs)

noncomputable def orderedValueSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) : ℂ :=
  Classical.choose (exists_tendsto_sum_range_cpowWeight_character χ hχ s hs)

lemma tendsto_sum_range_orderedValueSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) atTop
      (𝓝 (orderedValueSeries χ hχ s hs)) :=
  Classical.choose_spec (exists_tendsto_sum_range_cpowWeight_character χ hχ s hs)

lemma norm_orderedValueSeries_sub_sum_range_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖orderedValueSeries χ hχ s hs - ∑ k ∈ range m, cpowWeight s k * χ k‖ ≤
      q * ((m : ℝ) ^ (-s.re) + (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)) := by
  let P : ℕ → ℂ := fun n => ∑ k ∈ range n, cpowWeight s k * χ k
  have hP : Tendsto P atTop (𝓝 (orderedValueSeries χ hχ s hs)) := by
    simpa only [P] using tendsto_sum_range_orderedValueSeries χ hχ s hs
  have hleft : Tendsto (fun n => ‖P (n + 1) - P m‖) atTop
      (𝓝 ‖orderedValueSeries χ hχ s hs - P m‖) :=
    ((hP.comp (tendsto_add_atTop_nat 1)).sub_const (P m)).norm
  have hright : Tendsto
      (fun n : ℕ => q * (‖cpowWeight s n‖ + ‖cpowWeight s m‖ +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re))) atTop
      (𝓝 (q * ((m : ℝ) ^ (-s.re) +
        (‖s‖ / s.re) * (m : ℝ) ^ (-s.re)))) := by
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hwm : ‖cpowWeight s m‖ = (m : ℝ) ^ (-s.re) := by
      rw [cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
      simp
    simpa only [zero_add, hwm, add_assoc] using
      ((tendsto_norm_cpowWeight_nat_atTop s hs).add_const
        (‖cpowWeight s m‖ + (‖s‖ / s.re) * (m : ℝ) ^ (-s.re))).const_mul (q : ℝ)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : m < n + 1 := Nat.lt_succ_of_le hn
  have htail := norm_sum_Ico_cpowWeight_character_le χ hχ s hs hm hmn
  rw [Finset.sum_Ico_eq_sub _ hmn.le] at htail
  simpa only [P, Nat.add_sub_cancel] using htail

def rightHalfPlane : Set ℂ := {s | 0 < s.re}

noncomputable def valuePartialSum (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ range N, cpowWeight s n * χ n

noncomputable def orderedValueFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) : ℂ :=
  if hs : 0 < s.re then orderedValueSeries χ hχ s hs else 0

lemma orderedValueFunction_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    orderedValueFunction χ hχ s = orderedValueSeries χ hχ s hs := by
  simp only [orderedValueFunction, dite_eq_left hs]

noncomputable def compactValueTailMajorant (q : ℕ) (δ M : ℝ) (m : ℕ) : ℝ :=
  q * (m : ℝ) ^ (-δ) * (1 + M / δ)

private lemma wu12_tendsto_compactValueTailMajorant (q : ℕ) {δ M : ℝ} (hδ : 0 < δ) :
    Tendsto (compactValueTailMajorant q δ M) atTop (𝓝 0) := by
  have hp := (tendsto_rpow_neg_atTop hδ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  unfold compactValueTailMajorant
  simpa [mul_assoc] using (hp.const_mul (q : ℝ)).mul_const (1 + M / δ)

private lemma wu12_compact_uniform_value_tail
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ rightHalfPlane) :
    TendstoUniformlyOn (valuePartialSum χ) (orderedValueFunction χ hχ) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨smin, hsmin, hmin⟩ := hK.exists_isMinOn hKne continuous_re.continuousOn
  let δ : ℝ := smin.re
  have hδ : 0 < δ := hKU hsmin
  have hδK : ∀ s ∈ K, δ ≤ s.re := hmin
  obtain ⟨smax, hsmax, hmax⟩ := hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let M : ℝ := ‖smax‖
  have hM : 0 ≤ M := norm_nonneg smax
  have hMK : ∀ s ∈ K, ‖s‖ ≤ M := hmax
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hmaj := (wu12_tendsto_compactValueTailMajorant q hδ (M := M)).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hε)
  rw [eventually_atTop] at hmaj
  obtain ⟨N, hN⟩ := hmaj
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro s hsK
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have htail := norm_orderedValueSeries_sub_sum_range_le χ hχ s (hKU hsK) hn1
  rw [orderedValueFunction_eq χ hχ s (hKU hsK), dist_eq]
  change ‖orderedValueSeries χ hχ s (hKU hsK) - valuePartialSum χ n s‖ < ε
  refine htail.trans_lt ?_
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpow : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hnR (neg_le_neg (hδK s hsK))
  have hdiv : ‖s‖ / s.re ≤ M / δ :=
    div_le_div₀ hM (hMK s hsK) hδ (hδK s hsK)
  have hbound : q * ((n : ℝ) ^ (-s.re) +
      (‖s‖ / s.re) * (n : ℝ) ^ (-s.re)) ≤ compactValueTailMajorant q δ M n := by
    unfold compactValueTailMajorant
    have hp0 : 0 ≤ (n : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
    have hpδ0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg (by positivity) _
    have hd0 : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) (hKU hsK).le
    calc
      _ ≤ q * ((n : ℝ) ^ (-δ) + (M / δ) * (n : ℝ) ^ (-δ)) := by gcongr
      _ = _ := by ring
  have hnon : 0 ≤ compactValueTailMajorant q δ M n := by
    unfold compactValueTailMajorant
    positivity
  exact hbound.trans_lt (by
    have := hN n hnN
    simpa [Real.dist_eq, abs_of_nonneg hnon] using this)

theorem tendstoLocallyUniformlyOn_valuePartialSum
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    TendstoLocallyUniformlyOn (valuePartialSum χ) (orderedValueFunction χ hχ)
      atTop rightHalfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact]
  · intro K hKU hK
    exact wu12_compact_uniform_value_tail χ hχ hK hKU
  · exact continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi

private lemma wu12_differentiable_valuePartialSum
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    Differentiable ℂ (valuePartialSum χ N) := by
  unfold valuePartialSum
  apply Differentiable.fun_sum
  intro n hn
  rcases n with _ | n
  · rw [character_nat_zero_of_ne_one χ hχ]
    simp
  · apply Differentiable.mul
    · unfold cpowWeight
      exact Differentiable.const_cpow (by fun_prop)
        (Or.inl (by exact_mod_cast Nat.succ_ne_zero n))
    · fun_prop

theorem differentiableOn_orderedValueFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (orderedValueFunction χ hχ) rightHalfPlane := by
  exact (tendstoLocallyUniformlyOn_valuePartialSum χ hχ).differentiableOn
    (Eventually.of_forall fun N =>
      (wu12_differentiable_valuePartialSum χ hχ N).differentiableOn)
    (continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi)

lemma orderedValueSeries_eq_LFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    orderedValueSeries χ hχ s (by linarith) = χ.LFunction s := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    refine (LSeries.abscissaOfAbsConv_le_of_le_const ?_).trans_lt ?_
    · exact ⟨1, fun n _ => χ.norm_le_one n⟩
    · exact_mod_cast hs
  have hsum := (LSeriesSummable_of_abscissaOfAbsConv_lt_re habs).LSeriesHasSum
  have hterm (n : ℕ) : LSeries.term (fun k : ℕ => χ k) s n = cpowWeight s n * χ n := by
    rcases n with _ | n
    · rw [LSeries.term_zero, character_nat_zero_of_ne_one χ hχ]
      simp
    · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpowWeight_nat_eq, cpow_neg]
      ring
  have hseries : Tendsto (fun n : ℕ => ∑ k ∈ range n, cpowWeight s k * χ k) atTop
      (𝓝 (χ.LFunction s)) := by
    rw [χ.LFunction_eq_LSeries hs]
    exact (hsum.congr_fun fun n => (hterm n).symm).tendsto_sum_nat
  exact tendsto_nhds_unique
    (tendsto_sum_range_orderedValueSeries χ hχ s (by linarith)) hseries

theorem orderedValueSeries_eq_LFunction_of_re_pos
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    orderedValueSeries χ hχ s hs = χ.LFunction s := by
  let U : Set ℂ := rightHalfPlane
  have hUopen : IsOpen U := continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hF : AnalyticOnNhd ℂ (orderedValueFunction χ hχ) U :=
    (differentiableOn_orderedValueFunction χ hχ).analyticOnNhd hUopen
  have hL : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ |>.mono
      (subset_univ U)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U, rightHalfPlane]
  have hevent : orderedValueFunction χ hχ =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hone : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage (Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
        (by change (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [hone] with z hz
    rw [orderedValueFunction_eq χ hχ z (lt_trans zero_lt_one hz)]
    exact orderedValueSeries_eq_LFunction χ hχ z hz
  have hall := hF.eqOn_of_preconnected_of_eventuallyEq hL hpre htwo hevent
  exact (orderedValueFunction_eq χ hχ s hs).symm.trans (hall hs)

end DirichletLConditionalValueSeries

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalDerivativeSeries

open Complex Finset Filter Set

open scoped Topology

namespace DirichletLConditionalDerivativeSeries

open DirichletLWeakStripDerivative DirichletLAbelWeightVariation

variable {q : ℕ} [NeZero q]

lemma logCpowWeight_nat_eq (s : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    logCpowWeight s k = -(Complex.log (k : ℂ)) * (k : ℂ) ^ (-s) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hcast : ((k : ℝ) : ℂ) = (k : ℂ) := by norm_num
  rw [logCpowWeight, cpowWeight, Complex.ofReal_log hk0, hcast]

omit [NeZero q] in

lemma logCpowWeight_abel_Ico (χ : DirichletCharacter ℂ q) (s : ℂ)
    {m n : ℕ} (_hm : 1 ≤ m) (hmn : m < n) :
    ∑ k ∈ Ico m n, logCpowWeight s k * χ k =
      logCpowWeight s (n - 1 : ℕ) * (∑ k ∈ range n, χ k) -
        logCpowWeight s m * (∑ k ∈ range m, χ k) -
        ∑ k ∈ Ico m (n - 1),
          (logCpowWeight s (k + 1 : ℕ) - logCpowWeight s k) *
            (∑ j ∈ range (k + 1), χ j) := by
  exact abel_Ico χ (fun k : ℕ => logCpowWeight s k) hmn

lemma norm_sum_Ico_logCpowWeight_character_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    ‖∑ k ∈ Ico m n, logCpowWeight s k * χ k‖ ≤
      q * (‖logCpowWeight s (n - 1 : ℕ)‖ + ‖logCpowWeight s m‖ +
        logVariationBudget s m) := by
  rw [logCpowWeight_abel_Ico χ s hm hmn]
  calc
    _ ≤ ‖logCpowWeight s (n - 1 : ℕ) * (∑ k ∈ range n, χ k)‖ +
          ‖logCpowWeight s m * (∑ k ∈ range m, χ k)‖ +
          ‖∑ k ∈ Ico m (n - 1),
            (logCpowWeight s (k + 1 : ℕ) - logCpowWeight s k) *
              (∑ j ∈ range (k + 1), χ j)‖ := by
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖logCpowWeight s (n - 1 : ℕ)‖ * q +
          ‖logCpowWeight s m‖ * q +
          ∑ k ∈ Ico m (n - 1),
            (‖logCpowWeight s (k + 1 : ℕ) - logCpowWeight s k‖ * q) := by
      gcongr
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ n
      · rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ m
      · refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        gcongr
        exact norm_sum_range_character_le_modulus χ hχ (k + 1)
    _ = q * (‖logCpowWeight s (n - 1 : ℕ)‖ + ‖logCpowWeight s m‖ +
          ∑ k ∈ Ico m (n - 1),
            ‖logCpowWeight s (k + 1 : ℕ) - logCpowWeight s k‖) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ q * (‖logCpowWeight s (n - 1 : ℕ)‖ + ‖logCpowWeight s m‖ +
          logVariationBudget s m) := by
      gcongr
      simpa only [Nat.pred_eq_sub_one, Nat.cast_add, Nat.cast_one] using
        sum_norm_logCpowWeight_sub_le s hs hm (Nat.le_pred_of_lt hmn)

lemma tendsto_norm_logCpowWeight_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ‖logCpowWeight s n‖) atTop (𝓝 0) := by
  have hreal : Tendsto (fun x : ℝ => Real.log x / x ^ s.re) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  have hnat := hreal.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ => ‖logCpowWeight s n‖) =ᶠ[atTop]
      (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ s.re) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    rw [logCpowWeight, norm_mul, norm_neg, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hlog, cpowWeight,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp only [neg_re]
    rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
  exact (tendsto_congr' heq).2 hnat

lemma tendsto_logVariationBudget_nat_atTop (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => logVariationBudget s n) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hs
  have hl : Tendsto (fun x : ℝ => Real.log x / x ^ s.re) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  have hcomb : Tendsto
      (fun x : ℝ => (1 / s.re + ‖s‖ / s.re ^ 2) * x ^ (-s.re) +
        (‖s‖ / s.re) * (Real.log x / x ^ s.re)) atTop (𝓝 0) := by
    simpa using
      ((hp.const_mul (1 / s.re + ‖s‖ / s.re ^ 2)).add
        (hl.const_mul (‖s‖ / s.re)))
  have hnat := hcomb.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have heq : (fun n : ℕ => logVariationBudget s n) =ᶠ[atTop]
      (fun n : ℕ => (1 / s.re + ‖s‖ / s.re ^ 2) * (n : ℝ) ^ (-s.re) +
        (‖s‖ / s.re) * (Real.log n / (n : ℝ) ^ s.re)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hdiv : Real.log (n : ℝ) / (n : ℝ) ^ s.re =
        Real.log (n : ℝ) * (n : ℝ) ^ (-s.re) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
    rw [logVariationBudget, hdiv]
    field_simp [hs.ne']
    ring
  exact (tendsto_congr' heq).2 hnat

lemma cauchySeq_sum_range_logCpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    CauchySeq (fun n : ℕ => ∑ k ∈ range n, logCpowWeight s k * χ k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  let δ : ℝ := ε / (3 * q)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hq)
  have he := (tendsto_norm_logCpowWeight_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  have hb := (tendsto_logVariationBudget_nat_atTop s hs).eventually
    (Metric.ball_mem_nhds (x := (0 : ℝ)) hδ)
  rw [eventually_atTop] at he hb
  rcases he with ⟨Ne, hNe⟩
  rcases hb with ⟨Nb, hNb⟩

  have hdist (m n : ℕ) (hm : max 1 (max Ne Nb) ≤ m) (hmn : m < n) :
      dist (∑ k ∈ range m, logCpowWeight s k * χ k)
        (∑ k ∈ range n, logCpowWeight s k * χ k) < ε := by
    have hm1 : 1 ≤ m := (le_max_left 1 (max Ne Nb)).trans hm
    have hmE : Ne ≤ m := (le_max_of_le_right (le_max_left Ne Nb)).trans hm
    have hmB : Nb ≤ m := (le_max_of_le_right (le_max_right Ne Nb)).trans hm
    have hgm : ‖logCpowWeight s m‖ < δ := by
      simpa [Real.dist_eq] using hNe m hmE
    have hbm : logVariationBudget s m < δ := by
      have := hNb m hmB
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold logVariationBudget; positivity)] at this
      exact this
    have hpredE : Ne ≤ n - 1 := hmE.trans (Nat.le_pred_of_lt hmn)
    have hgpred : ‖logCpowWeight s (n - 1 : ℕ)‖ < δ := by
      simpa [Real.dist_eq] using hNe (n - 1) hpredE
    rw [dist_eq, ← norm_neg, neg_sub, ← Finset.sum_Ico_eq_sub _ hmn.le]
    calc
      _ ≤ q * (‖logCpowWeight s (n - 1 : ℕ)‖ + ‖logCpowWeight s m‖ +
          logVariationBudget s m) :=
        norm_sum_Ico_logCpowWeight_character_le χ hχ s hs hm1 hmn
      _ < q * (δ + δ + δ) :=
        mul_lt_mul_of_pos_left (by linarith only [hgpred, hgm, hbm]) hq
      _ = ε := by dsimp [δ]; field_simp; ring
  refine ⟨max 1 (max Ne Nb), ?_⟩
  intro m hm n hn
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact hdist m n hm hmn
  · simp [hε]
  · simpa only [dist_comm] using hdist n m hn hnm

lemma exists_tendsto_sum_range_logCpowWeight_character
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    ∃ L : ℂ, Tendsto (fun n : ℕ => ∑ k ∈ range n, logCpowWeight s k * χ k)
      atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_sum_range_logCpowWeight_character χ hχ s hs)

noncomputable def orderedLogDerivativeSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) : ℂ :=
  Classical.choose (exists_tendsto_sum_range_logCpowWeight_character χ hχ s hs)

lemma tendsto_sum_range_orderedLogDerivativeSeries
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, logCpowWeight s k * χ k) atTop
      (𝓝 (orderedLogDerivativeSeries χ hχ s hs)) :=
  Classical.choose_spec (exists_tendsto_sum_range_logCpowWeight_character χ hχ s hs)

lemma norm_orderedLogDerivativeSeries_sub_sum_range_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖orderedLogDerivativeSeries χ hχ s hs -
        ∑ k ∈ range m, logCpowWeight s k * χ k‖ ≤
      q * (‖logCpowWeight s m‖ + logVariationBudget s m) := by
  let P : ℕ → ℂ := fun n => ∑ k ∈ range n, logCpowWeight s k * χ k
  have hP : Tendsto P atTop (𝓝 (orderedLogDerivativeSeries χ hχ s hs)) := by
    simpa only [P] using tendsto_sum_range_orderedLogDerivativeSeries χ hχ s hs
  have hleft : Tendsto (fun n => ‖P (n + 1) - P m‖) atTop
      (𝓝 ‖orderedLogDerivativeSeries χ hχ s hs - P m‖) :=
    ((hP.comp (tendsto_add_atTop_nat 1)).sub_const (P m)).norm
  have hright : Tendsto
      (fun n : ℕ => q * (‖logCpowWeight s n‖ + ‖logCpowWeight s m‖ +
        logVariationBudget s m)) atTop
      (𝓝 (q * (‖logCpowWeight s m‖ + logVariationBudget s m))) := by
    simpa only [zero_add, add_assoc] using
      ((tendsto_norm_logCpowWeight_nat_atTop s hs).add_const
        (‖logCpowWeight s m‖ + logVariationBudget s m)).const_mul (q : ℝ)
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have hmn : m < n + 1 := Nat.lt_succ_of_le hn
  have htail := norm_sum_Ico_logCpowWeight_character_le χ hχ s hs hm hmn
  rw [Finset.sum_Ico_eq_sub _ hmn.le] at htail
  simpa only [P, Nat.add_sub_cancel] using htail

lemma orderedLogDerivativeSeries_eq_deriv_LFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 1 < s.re) :
    orderedLogDerivativeSeries χ hχ s (by linarith) = deriv χ.LFunction s := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    refine (LSeries.abscissaOfAbsConv_le_of_le_const ?_).trans_lt ?_
    · exact ⟨1, fun n _ => χ.norm_le_one n⟩
    · exact_mod_cast hs
  have hsum := (LSeriesSummable_logMul_of_lt_re habs).LSeriesHasSum
  have hterm (n : ℕ) :
      -(LSeries.term (LSeries.logMul (fun k : ℕ => χ k)) s n) =
        logCpowWeight s n * χ n := by
    rcases n with _ | n
    · simp [logCpowWeight, cpowWeight]
    · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),
        logCpowWeight_nat_eq s (Nat.succ_pos n), cpow_neg]
      dsimp only [LSeries.logMul]
      ring
  have hordered := tendsto_sum_range_orderedLogDerivativeSeries χ hχ s (by linarith)
  have hseries : Tendsto
      (fun n : ℕ => ∑ k ∈ range n, logCpowWeight s k * χ k) atTop
      (𝓝 (deriv χ.LFunction s)) := by
    have hderiv : deriv χ.LFunction s =
        -LSeries (LSeries.logMul (fun n : ℕ => χ n)) s :=
      (DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs).trans
        (LSeries_deriv habs)
    have hsum' : HasSum (fun n : ℕ => logCpowWeight s n * χ n)
        (deriv χ.LFunction s) := by
      rw [hderiv]
      exact (HasSum.neg hsum).congr_fun fun n => (hterm n).symm
    exact hsum'.tendsto_sum_nat
  exact tendsto_nhds_unique hordered hseries

end DirichletLConditionalDerivativeSeries

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLGlobalConductorLogValueBound

open Complex Finset

namespace DirichletLGlobalConductorLogValueBound

open DirichletLAbelWeightVariation

open DirichletLConditionalValueSeries

variable {q : ℕ} [NeZero q]

noncomputable def dirichletLHeightBlock (t : ℝ) : ℕ := ⌊|t|⌋₊ + 1

noncomputable def dirichletLConductorHeightCutoff (q : ℕ) (t : ℝ) : ℕ :=
  q * dirichletLHeightBlock t

private lemma wu46_character_nat_zero_of_ne_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ (0 : ℕ) = 0 := by
  exact DirichletLConditionalValueSeries.character_nat_zero_of_ne_one χ hχ

lemma two_le_modulus_of_ne_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : 2 ≤ q := by
  have hq1 : q ≠ 1 := by
    intro h
    subst q
    exact hχ (Subsingleton.elim _ _)
  exact (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩)

lemma abs_lt_heightBlock (t : ℝ) : |t| < dirichletLHeightBlock t := by
  simpa [dirichletLHeightBlock, Nat.cast_add, Nat.cast_one] using
    (Nat.lt_floor_add_one |t|)

lemma one_le_heightBlock (t : ℝ) : 1 ≤ dirichletLHeightBlock t := by
  simp [dirichletLHeightBlock]

lemma two_le_conductorHeightCutoff
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    2 ≤ dirichletLConductorHeightCutoff q t := by
  unfold dirichletLConductorHeightCutoff
  calc
    2 ≤ q := two_le_modulus_of_ne_one χ hχ
    _ = q * 1 := by simp
    _ ≤ q * dirichletLHeightBlock t := Nat.mul_le_mul_left q (one_le_heightBlock t)

lemma log_conductorHeightCutoff_pos
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    0 < Real.log (dirichletLConductorHeightCutoff q t) := by
  apply Real.log_pos
  exact_mod_cast (two_le_conductorHeightCutoff χ hχ t)

lemma rpow_one_sub_le_exp_one
    {m k : ℕ} {σ : ℝ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hnear : 1 - 1 / Real.log m ≤ σ) :
    (k : ℝ) ^ (1 - σ) ≤ Real.exp 1 := by
  have hlogm : 0 < Real.log (m : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hm
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  rw [Real.rpow_def_of_pos hkpos]
  apply Real.exp_le_exp.mpr
  have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
  have hlogle : Real.log (k : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hkpos (by exact_mod_cast hkm)
  have hene : 1 - σ ≤ 1 / Real.log (m : ℝ) := by linarith
  calc
    Real.log (k : ℝ) * (1 - σ)
        ≤ Real.log (k : ℝ) * (1 / Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hene hlogk0
    _ ≤ Real.log (m : ℝ) * (1 / Real.log (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hlogle (by positivity)
    _ = 1 := mul_one_div_cancel hlogm.ne'

private lemma wu46_norm_prefix_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hnear : 1 - 1 / Real.log m ≤ σ) :
    ‖∑ k ∈ range m, cpowWeight (σ + I * t) k * χ k‖ ≤
      2 * Real.exp 1 * (1 + Real.log m) := by
  calc
    _ ≤ ∑ k ∈ range m, ‖cpowWeight (σ + I * t) k * χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range m, 2 * Real.exp 1 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        rw [wu46_character_nat_zero_of_ne_one χ hχ]
        simp
        exact Real.exp_pos 1 |>.le
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hkm : k < m := Finset.mem_range.mp hk
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_ne_zero hk0)
        have hpow := rpow_one_sub_le_exp_one hm hk1 hkm.le hnear
        have hinv : (k : ℝ)⁻¹ ≤ 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
          rw [inv_eq_one_div, show 2 * ((k + 1 : ℕ) : ℝ)⁻¹ =
            2 / ((k + 1 : ℕ) : ℝ) by rw [div_eq_mul_inv]]
          rw [div_le_div_iff₀ hkpos (by positivity)]
          push_cast
          have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        calc
          ‖cpowWeight (σ + I * t) k * χ k‖
              = ‖cpowWeight (σ + I * t) k‖ * ‖χ k‖ := norm_mul _ _
          _ ≤ ‖cpowWeight (σ + I * t) k‖ := by
            exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one k)
          _ = (k : ℝ) ^ (-σ) := by
            rw [cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
            simp
          _ = (k : ℝ) ^ (1 - σ) * (k : ℝ)⁻¹ := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hkpos]
            congr 1
            ring
          _ ≤ Real.exp 1 * (k : ℝ)⁻¹ := by gcongr
          _ ≤ Real.exp 1 * (2 * ((k + 1 : ℕ) : ℝ)⁻¹) := by gcongr
          _ = 2 * Real.exp 1 * ((k + 1 : ℕ) : ℝ)⁻¹ := by ring
    _ = 2 * Real.exp 1 * (harmonic m : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
    _ ≤ 2 * Real.exp 1 * (1 + Real.log m) := by
      gcongr
      exact_mod_cast harmonic_le_one_add_log m

private lemma wu46_norm_tail_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ}
    (hσlower : 1 / 2 ≤ σ) (_hσupper : σ ≤ 2)
    (hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ) :
    ‖orderedValueSeries χ hχ (σ + I * t)
        (by have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
            simpa using hσpos) -
        ∑ k ∈ range (dirichletLConductorHeightCutoff q t),
          cpowWeight (σ + I * t) k * χ k‖ ≤ 7 * Real.exp 1 := by
  let H := dirichletLHeightBlock t
  let m := dirichletLConductorHeightCutoff q t
  have hm : 2 ≤ m := two_le_conductorHeightCutoff χ hχ t
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast one_le_heightBlock t
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
  have htH : |t| < (H : ℝ) := by simpa [H] using abs_lt_heightBlock t
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
  have hsre : (σ + I * t : ℂ).re = σ := by simp
  have hnorm : ‖(σ + I * t : ℂ)‖ ≤ σ + |t| := by
    calc
      _ ≤ ‖(σ : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
      _ = |σ| + |t| := by simp
      _ = σ + |t| := by rw [abs_of_pos hσpos]
  have hratio : ‖(σ + I * t : ℂ)‖ / σ ≤ 4 + 2 * |t| := by
    rw [div_le_iff₀ hσpos]
    nlinarith [abs_nonneg t]
  have hheightpay : (1 + ‖(σ + I * t : ℂ)‖ / σ) / (H : ℝ) ≤ 7 := by
    rw [div_le_iff₀ hHpos]
    nlinarith
  have hpow : (m : ℝ) ^ (1 - σ) ≤ Real.exp 1 :=
    rpow_one_sub_le_exp_one hm (by omega) (le_refl m) (by simpa [m] using hnear)
  have htail := norm_orderedValueSeries_sub_sum_range_le
    χ hχ (σ + I * t) (by simpa using hσpos) (m := m) (by omega)
  have hfactor : (q : ℝ) * (m : ℝ) ^ (-σ) = (m : ℝ) ^ (1 - σ) / H := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hmcast : (m : ℝ) = (q : ℝ) * (H : ℝ) := by
      simp [m, H, dirichletLConductorHeightCutoff]
    rw [show -σ = (1 - σ) + (-1) by ring, Real.rpow_add (by positivity),
      Real.rpow_neg_one, hmcast, div_eq_mul_inv]
    field_simp
  calc
    _ ≤ (q : ℝ) * ((m : ℝ) ^ (-σ) +
        (‖(σ + I * t : ℂ)‖ / σ) * (m : ℝ) ^ (-σ)) := by
          simpa [m, hsre] using htail
    _ = ((m : ℝ) ^ (1 - σ) / H) *
        (1 + ‖(σ + I * t : ℂ)‖ / σ) := by rw [← hfactor]; ring
    _ = (m : ℝ) ^ (1 - σ) *
        ((1 + ‖(σ + I * t : ℂ)‖ / σ) / H) := by ring
    _ ≤ Real.exp 1 * 7 := by gcongr
    _ = 7 * Real.exp 1 := by ring

theorem norm_LFunction_le_thirtytwo_mul_one_add_log_conductorHeightCutoff
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ}
    (hσlower : 1 / 2 ≤ σ) (hσupper : σ ≤ 2)
    (hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ) :
    ‖χ.LFunction (σ + I * t)‖ ≤
      32 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) := by
  let m := dirichletLConductorHeightCutoff q t
  have hm : 2 ≤ m := two_le_conductorHeightCutoff χ hχ t
  have hlog0 : 0 ≤ Real.log (m : ℝ) :=
    (log_conductorHeightCutoff_pos χ hχ t).le
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
  have hseries := orderedValueSeries_eq_LFunction_of_re_pos
    χ hχ (σ + I * t) (by simpa using hσpos)
  have hprefix := wu46_norm_prefix_le χ hχ (σ := σ) (t := t) (m := m)
    hm (by simpa [m] using hnear)
  have htail := wu46_norm_tail_le χ hχ hσlower hσupper hnear
  change ‖χ.LFunction (σ + I * t)‖ ≤ 32 * (1 + Real.log (m : ℝ))
  rw [← hseries]
  calc
    _ ≤ ‖orderedValueSeries χ hχ (σ + I * t) (by simpa using hσpos) -
          ∑ k ∈ range m, cpowWeight (σ + I * t) k * χ k‖ +
        ‖∑ k ∈ range m, cpowWeight (σ + I * t) k * χ k‖ :=
          norm_le_norm_sub_add _ _
    _ ≤ 7 * Real.exp 1 + 2 * Real.exp 1 * (1 + Real.log m) := by
      gcongr
    _ ≤ 32 * (1 + Real.log m) := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_three
      nlinarith

end DirichletLGlobalConductorLogValueBound

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLConditionalDerivativeAnalyticContinuation

open Complex Finset Filter Set

open scoped Topology

namespace DirichletLConditionalDerivativeAnalyticContinuation

open DirichletLConditionalDerivativeSeries DirichletLAbelWeightVariation

variable {q : ℕ} [NeZero q]

def rightHalfPlane : Set ℂ := {s | 0 < s.re}

noncomputable def derivativePartialSum (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ range N, logCpowWeight s n * χ n

noncomputable def orderedDerivativeFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) : ℂ :=
  if hs : 0 < s.re then orderedLogDerivativeSeries χ hχ s hs else 0

lemma orderedDerivativeFunction_eq (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    orderedDerivativeFunction χ hχ s = orderedLogDerivativeSeries χ hχ s hs := by
  simp only [orderedDerivativeFunction, dite_eq_left hs]

private lemma wu31_norm_logCpowWeight_le {δ : ℝ}
    {s : ℂ} (hre : δ ≤ s.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖logCpowWeight s n‖ ≤ Real.log n / (n : ℝ) ^ δ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [logCpowWeight, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog, cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  simp only [neg_re]
  rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
  gcongr

private lemma wu31_logVariationBudget_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {s : ℂ} (hre : δ ≤ s.re) (hnorm : ‖s‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    logVariationBudget s n ≤
      (1 / δ + M / δ ^ 2) * (n : ℝ) ^ (-δ) +
        (M / δ) * (Real.log n / (n : ℝ) ^ δ) := by
  have hre0 : 0 < s.re := hδ.trans_le hre
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hpow : (n : ℝ) ^ (-s.re) ≤ (n : ℝ) ^ (-δ) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hre)
  have hinv : 1 / s.re ≤ 1 / δ := by
    exact one_div_le_one_div_of_le hδ hre
  have hnormdiv : ‖s‖ / s.re ≤ M / δ := by
    exact div_le_div₀ hM hnorm hδ hre
  have hnormdiv2 : ‖s‖ / s.re ^ 2 ≤ M / δ ^ 2 :=
    div_le_div₀ hM hnorm (sq_pos_of_pos hδ) ((sq_le_sq₀ hδ.le hre0.le).2 hre)
  rw [logVariationBudget]
  have hid : Real.log (n : ℝ) / (n : ℝ) ^ δ =
      Real.log (n : ℝ) * (n : ℝ) ^ (-δ) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hn0.le]
  rw [hid]
  calc
    _ = (1 / s.re + ‖s‖ / s.re ^ 2) * (n : ℝ) ^ (-s.re) +
          (‖s‖ / s.re) * (Real.log n * (n : ℝ) ^ (-s.re)) := by
        field_simp [hre0.ne']
        ring
    _ ≤ (1 / δ + M / δ ^ 2) * (n : ℝ) ^ (-δ) +
          (M / δ) * (Real.log n * (n : ℝ) ^ (-δ)) := by
        gcongr
    _ = _ := by ring

noncomputable def compactTailMajorant (q : ℕ) (δ M : ℝ) (n : ℕ) : ℝ :=
  q * (Real.log n / (n : ℝ) ^ δ +
    (1 / δ + M / δ ^ 2) * (n : ℝ) ^ (-δ) +
    (M / δ) * (Real.log n / (n : ℝ) ^ δ))

private lemma wu31_tendsto_compactTailMajorant (q : ℕ) {δ M : ℝ} (hδ : 0 < δ) :
    Tendsto (compactTailMajorant q δ M) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ
  have hl : Tendsto (fun x : ℝ => Real.log x / x ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpn := hp.comp hn
  have hln := hl.comp hn
  unfold compactTailMajorant
  convert (((hln.add (hpn.const_mul (1 / δ + M / δ ^ 2))).add
    (hln.const_mul (M / δ))).const_mul (q : ℝ)) using 1 <;> simp

private lemma wu31_compact_uniform_tail
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ rightHalfPlane) :
    TendstoUniformlyOn (derivativePartialSum χ) (orderedDerivativeFunction χ hχ) atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.tendstoUniformlyOn_iff]
  obtain ⟨smin, hsmin, hmin⟩ :=
    hK.exists_isMinOn hKne continuous_re.continuousOn
  let δ : ℝ := smin.re
  have hδ : 0 < δ := hKU hsmin
  have hδK : ∀ s ∈ K, δ ≤ s.re := hmin
  obtain ⟨smax, hsmax, hmax⟩ :=
    hK.exists_isMaxOn hKne continuous_norm.continuousOn
  let M : ℝ := ‖smax‖
  have hM : 0 ≤ M := norm_nonneg smax
  have hMK : ∀ s ∈ K, ‖s‖ ≤ M := hmax
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hmaj := (wu31_tendsto_compactTailMajorant q hδ (M := M)).eventually
    (gt_mem_nhds hε)
  rw [eventually_atTop] at hmaj
  obtain ⟨N, hN⟩ := hmaj
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  intro s hs
  have hn1 : 1 ≤ n := (le_max_left 1 N).trans hn
  have hnN : N ≤ n := (le_max_right 1 N).trans hn
  have htail := norm_orderedLogDerivativeSeries_sub_sum_range_le χ hχ s
    (hKU hs) hn1
  rw [orderedDerivativeFunction_eq χ hχ s (hKU hs)]
  rw [dist_eq]
  change ‖orderedLogDerivativeSeries χ hχ s (hKU hs) - derivativePartialSum χ n s‖ < ε
  refine htail.trans_lt ?_
  have hweight := wu31_norm_logCpowWeight_le (hδK s hs) hn1
  have hbudget := wu31_logVariationBudget_le hδ hM (hδK s hs) (hMK s hs) hn1
  have hbound : q * (‖logCpowWeight s n‖ + logVariationBudget s n) ≤
      compactTailMajorant q δ M n := by
    unfold compactTailMajorant
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    simpa only [add_assoc] using add_le_add hweight hbudget
  exact hbound.trans_lt (hN n hnN)

theorem tendstoLocallyUniformlyOn_derivativePartialSum
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    TendstoLocallyUniformlyOn (derivativePartialSum χ)
      (orderedDerivativeFunction χ hχ) atTop rightHalfPlane := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact]
  · intro K hKU hK
    exact wu31_compact_uniform_tail χ hχ hK hKU
  · exact continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi

omit [NeZero q] in

private lemma wu31_differentiable_derivativePartialSum
    (χ : DirichletCharacter ℂ q) (N : ℕ) :
    Differentiable ℂ (derivativePartialSum χ N) := by
  unfold derivativePartialSum
  apply Differentiable.fun_sum
  intro n hn
  apply Differentiable.mul
  · rcases n with _ | n
    · simp [logCpowWeight, cpowWeight]
    · unfold logCpowWeight cpowWeight
      apply Differentiable.const_mul
      exact Differentiable.const_cpow (by fun_prop) (Or.inl (by
        exact_mod_cast Nat.succ_ne_zero n))
  · fun_prop

theorem differentiableOn_orderedDerivativeFunction
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (orderedDerivativeFunction χ hχ) rightHalfPlane := by
  exact (tendstoLocallyUniformlyOn_derivativePartialSum χ hχ).differentiableOn
    (Eventually.of_forall fun N => (wu31_differentiable_derivativePartialSum χ N).differentiableOn)
    (continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi)

theorem orderedLogDerivativeSeries_eq_deriv_LFunction_of_re_pos
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    orderedLogDerivativeSeries χ hχ s hs = deriv χ.LFunction s := by
  let U : Set ℂ := rightHalfPlane
  have hUopen : IsOpen U := continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hF : AnalyticOnNhd ℂ (orderedDerivativeFunction χ hχ) U :=
    (differentiableOn_orderedDerivativeFunction χ hχ).analyticOnNhd hUopen
  have hL : AnalyticOnNhd ℂ (deriv χ.LFunction) U :=
    ((χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).deriv.mono
      (subset_univ U)
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htwo : (2 : ℂ) ∈ U := by norm_num [U, rightHalfPlane]
  have hevent : orderedDerivativeFunction χ hχ =ᶠ[𝓝 (2 : ℂ)] deriv χ.LFunction := by
    have hone : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (continuous_re.isOpen_preimage (Ioi (1 : ℝ)) isOpen_Ioi).mem_nhds
        (by change (1 : ℝ) < (2 : ℂ).re; norm_num)
    filter_upwards [hone] with z hz
    rw [orderedDerivativeFunction_eq χ hχ z (lt_trans zero_lt_one hz)]
    exact orderedLogDerivativeSeries_eq_deriv_LFunction χ hχ z hz
  have hall := hF.eqOn_of_preconnected_of_eventuallyEq hL hpre htwo hevent
  exact (orderedDerivativeFunction_eq χ hχ s hs).symm.trans (hall hs)

end DirichletLConditionalDerivativeAnalyticContinuation

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLPrincipalEulerCorrectionLogBound

open Complex Finset

namespace DirichletCharacter

private lemma wu32_primeSubsetProduct_injective (q : ℕ) :
    Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) q.primeFactors.powerset := by
  have subset_of_prod_eq : ∀ t ∈ q.primeFactors.powerset,
      ∀ u ∈ q.primeFactors.powerset, (∏ p ∈ t, p) = (∏ p ∈ u, p) → t ⊆ u := by
    intro t ht u hu htu p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp ht hp)
    have hpd : p ∣ ∏ a ∈ u, a := htu ▸ Finset.dvd_prod_of_mem id hp
    obtain ⟨a, ha, hpa⟩ := (Prime.dvd_finsetProd_iff hpp.prime id).mp hpd
    have hap : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hu ha)
    have : p = a := (Nat.dvd_prime hap).mp hpa |>.resolve_left hpp.ne_one
    simpa [this] using ha
  intro t ht u hu htu
  exact Finset.Subset.antisymm (subset_of_prod_eq t ht u hu htu)
    (subset_of_prod_eq u hu t ht htu.symm)

lemma prod_one_add_inv_primeFactors_le_one_add_log (q : ℕ) (hq : 1 ≤ q) :
    (∏ p ∈ q.primeFactors, (1 + ((p : ℝ)⁻¹))) ≤ 1 + Real.log q := by
  let d : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  have himage : Finset.image d q.primeFactors.powerset ⊆ Finset.Icc 1 q := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    have ht' : t ⊆ q.primeFactors := Finset.mem_powerset.mp ht
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (ht' hp)).pos
    · exact Nat.le_of_dvd (lt_of_lt_of_le Nat.zero_lt_one hq)
        ((Finset.prod_dvd_prod_of_subset t q.primeFactors id ht').trans
          (Nat.prod_primeFactors_dvd q))
  have hsumImage :
      (∑ n ∈ Finset.image d q.primeFactors.powerset, ((n : ℝ)⁻¹)) =
        ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, ((p : ℝ)⁻¹) := by
    rw [Finset.sum_image (wu32_primeSubsetProduct_injective q)]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Nat.cast_prod, Finset.prod_inv_distrib]
  calc
    (∏ p ∈ q.primeFactors, (1 + ((p : ℝ)⁻¹))) =
        ∑ t ∈ q.primeFactors.powerset, ∏ p ∈ t, ((p : ℝ)⁻¹) := by
      simp_rw [add_comm (1 : ℝ), Finset.prod_add]
      simp
    _ = ∑ n ∈ Finset.image d q.primeFactors.powerset, ((n : ℝ)⁻¹) :=
      hsumImage.symm
    _ ≤ ∑ n ∈ Finset.Icc 1 q, ((n : ℝ)⁻¹) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg himage (by
        intro i hi hni
        positivity)
    _ = (harmonic q : ℝ) := by
      simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        congrArg (fun x : ℚ => (x : ℝ)) (harmonic_eq_sum_Icc (n := q)).symm
    _ ≤ 1 + Real.log q := by exact_mod_cast harmonic_le_one_add_log q

lemma principalEulerFactorNorm_le_one_add_inv
    {s : ℂ} (hs : 1 ≤ s.re) {p : ℕ} (hp : p.Prime) :
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ 1 + (p : ℝ)⁻¹ := by
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ)⁻¹ := by
    calc
      ‖(p : ℂ) ^ (-s)‖ ≤ ‖(p : ℂ) ^ (-(1 : ℂ))‖ := by
        apply Complex.norm_natCast_cpow_le_norm_natCast_cpow_of_pos hp.pos
        simp only [neg_re, one_re]
        linarith
      _ = (p : ℝ)⁻¹ := by
        rw [show -(1 : ℂ) = (-1 : ℤ) by norm_num, cpow_intCast]
        simp
  calc
    ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ 1 + (p : ℝ)⁻¹ := by simpa using add_le_add_left hpow 1

lemma principalEulerCorrectionNorm_le_one_add_log
    (q : ℕ) (hq : 1 ≤ q) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ 1 + Real.log q := by
  calc
    ‖∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ =
        ∏ p ∈ q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ := by simp
    _ ≤ ∏ p ∈ q.primeFactors, (1 + (p : ℝ)⁻¹) := by
      gcongr with p hp
      exact principalEulerFactorNorm_le_one_add_inv hs
        (Nat.prime_of_mem_primeFactors hp)
    _ ≤ 1 + Real.log q := prod_one_add_inv_primeFactors_le_one_add_log q hq

theorem norm_LFunctionTrivChar_le_one_add_log_mul_riemannZeta
    (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 ≤ s.re) (hsne : s ≠ 1) :
    ‖LFunctionTrivChar q s‖ ≤ (1 + Real.log q) * ‖riemannZeta s‖ := by
  rw [LFunctionTrivChar_eq_mul_riemannZeta hsne, norm_mul]
  exact mul_le_mul_of_nonneg_right
    (principalEulerCorrectionNorm_le_one_add_log q
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) hs) (norm_nonneg _)

theorem norm_LFunction_sq_le_one_add_log_mul_riemannZeta
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hquad : χ ^ 2 = 1)
    {s : ℂ} (hs : 1 ≤ s.re) (hsne : s ≠ 1) :
    ‖(χ ^ 2).LFunction s‖ ≤ (1 + Real.log q) * ‖riemannZeta s‖ := by
  rw [hquad, ← LFunctionTrivChar]
  exact norm_LFunctionTrivChar_le_one_add_log_mul_riemannZeta q hs hsne

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLWeakStripDifferenceBound

open Complex Set

namespace DirichletLWeakStripDifferenceBound


variable {q : ℕ} [NeZero q]

theorem integral_deriv_LFunction_eq_sub
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (σ₁ σ₂ t : ℝ) :
    (∫ σ in σ₁..σ₂, deriv χ.LFunction (σ + t * I)) =
      χ.LFunction (σ₂ + t * I) - χ.LFunction (σ₁ + t * I) := by
  have diff : ∀ σ : ℝ, DifferentiableAt ℂ χ.LFunction (σ + t * I) := by
    intro σ
    exact χ.differentiable_LFunction hχ (σ + t * I)
  apply intervalIntegral.integral_deriv_eq_sub'
  · exact deriv_fun_re diff
  · intro σ _
    exact (diff σ).restrictScalars ℝ |>.comp σ
      (DifferentiableAt.add_const (c := t * I) (differentiableAt_ofReal σ))
  · have hderiv : Continuous (deriv χ.LFunction) :=
      ((χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ).deriv.continuous
    exact hderiv.continuousOn.comp
      (continuous_ofReal.continuousOn.add continuousOn_const) (mapsTo_image _ _)

end DirichletLWeakStripDifferenceBound

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLGlobalConductorLogDerivativeBound

open Complex Finset

namespace DirichletLGlobalConductorLogDerivativeBound

open DirichletLAbelWeightVariation

open DirichletLConditionalDerivativeSeries

open DirichletLConditionalDerivativeAnalyticContinuation

open DirichletLGlobalConductorLogValueBound

variable {q : ℕ} [NeZero q]

private lemma wu47_character_nat_zero_of_ne_one
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : χ (0 : ℕ) = 0 := by
  exact DirichletLConditionalValueSeries.character_nat_zero_of_ne_one χ hχ

private lemma wu47_rpow_one_sub_le_exp_one
    {m k : ℕ} {σ : ℝ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hnear : 1 - 1 / Real.log m ≤ σ) :
    (k : ℝ) ^ (1 - σ) ≤ Real.exp 1 := by
  exact DirichletLGlobalConductorLogValueBound.rpow_one_sub_le_exp_one hm hk1 hkm hnear

private lemma wu47_norm_derivative_prefix_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hnear : 1 - 1 / Real.log m ≤ σ) :
    ‖∑ k ∈ range m, logCpowWeight (σ + I * t) k * χ k‖ ≤
      2 * Real.exp 1 * Real.log m * (1 + Real.log m) := by
  have hlogm0 : 0 ≤ Real.log (m : ℝ) := (Real.log_pos (by exact_mod_cast hm)).le
  calc
    _ ≤ ∑ k ∈ range m, ‖logCpowWeight (σ + I * t) k * χ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range m,
        2 * Real.exp 1 * Real.log m * ((k + 1 : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        rw [wu47_character_nat_zero_of_ne_one χ hχ]
        simp
        positivity
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hkm : k < m := Finset.mem_range.mp hk
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_lt_of_ne_zero hk0)
        have hpow := wu47_rpow_one_sub_le_exp_one hm hk1 hkm.le hnear
        have hlogk0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
        have hlogkm : Real.log (k : ℝ) ≤ Real.log (m : ℝ) :=
          Real.strictMonoOn_log.monotoneOn hkpos
            (show (0 : ℝ) < (m : ℝ) by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm))
            (by exact_mod_cast hkm.le)
        have hinv : (k : ℝ)⁻¹ ≤ 2 * ((k + 1 : ℕ) : ℝ)⁻¹ := by
          rw [inv_eq_one_div, show 2 * ((k + 1 : ℕ) : ℝ)⁻¹ =
            2 / ((k + 1 : ℕ) : ℝ) by rw [div_eq_mul_inv]]
          rw [div_le_div_iff₀ hkpos (by positivity)]
          push_cast
          have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          nlinarith
        calc
          ‖logCpowWeight (σ + I * t) k * χ k‖
              ≤ ‖logCpowWeight (σ + I * t) k‖ := by
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one k)
          _ = Real.log (k : ℝ) * (k : ℝ) ^ (-σ) := by
                rw [logCpowWeight, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
                  abs_of_nonneg hlogk0, cpowWeight,
                  Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
                simp
          _ = Real.log (k : ℝ) * ((k : ℝ) ^ (1 - σ) * (k : ℝ)⁻¹) := by
                rw [← Real.rpow_neg_one, ← Real.rpow_add hkpos]
                congr 2
                ring
          _ ≤ Real.log m * (Real.exp 1 * (k : ℝ)⁻¹) := by
                exact mul_le_mul hlogkm
                  (mul_le_mul_of_nonneg_right hpow (by positivity))
                  (by positivity) hlogm0
          _ ≤ Real.log m * (Real.exp 1 *
                (2 * ((k + 1 : ℕ) : ℝ)⁻¹)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hinv (Real.exp_pos 1).le) hlogm0
          _ = 2 * Real.exp 1 * Real.log m * ((k + 1 : ℕ) : ℝ)⁻¹ := by ring
    _ = 2 * Real.exp 1 * Real.log m * (harmonic m : ℝ) := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [Finset.mul_sum]
    _ ≤ 2 * Real.exp 1 * Real.log m * (1 + Real.log m) := by
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast harmonic_le_one_add_log m)
        (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos 1).le) hlogm0)

private lemma wu47_norm_derivative_tail_le
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ}
    (hσlower : 1 / 2 ≤ σ) (hσupper : σ ≤ 2)
    (hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ) :
    ‖orderedLogDerivativeSeries χ hχ (σ + I * t)
        (by have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
            simpa using hσpos) -
        ∑ k ∈ range (dirichletLConductorHeightCutoff q t),
          logCpowWeight (σ + I * t) k * χ k‖ ≤
      3 * (14 + 7 * Real.log (dirichletLConductorHeightCutoff q t)) := by
  let H := dirichletLHeightBlock t
  let m := dirichletLConductorHeightCutoff q t
  let s : ℂ := σ + I * t
  let L : ℝ := Real.log m
  let P : ℝ := (m : ℝ) ^ (1 - σ)
  have hm : 2 ≤ m := two_le_conductorHeightCutoff χ hχ t
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast one_le_heightBlock t
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le zero_lt_one hH1
  have htH : |t| < (H : ℝ) := by simpa [H] using abs_lt_heightBlock t
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
  have hL0 : 0 ≤ L := (log_conductorHeightCutoff_pos χ hχ t).le
  have hP0 : 0 ≤ P := by positivity
  have hP : P ≤ Real.exp 1 :=
    wu47_rpow_one_sub_le_exp_one hm (by omega) (le_refl m) (by simpa [m] using hnear)
  have he : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hnorm : ‖s‖ ≤ σ + |t| := by
    dsimp [s]
    calc
      _ ≤ ‖(σ : ℂ)‖ + ‖I * (t : ℂ)‖ := norm_add_le _ _
      _ = |σ| + |t| := by simp
      _ = σ + |t| := by rw [abs_of_pos hσpos]
  have hnormH : ‖s‖ / (H : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hHpos]
    nlinarith
  have hinv : 1 / σ ≤ 2 := by
    rw [div_le_iff₀ hσpos]
    nlinarith
  have hinv2 : 1 / σ ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos hσpos)]
    nlinarith
  have hsre : s.re = σ := by simp [s]
  have hfactor : (q : ℝ) * (m : ℝ) ^ (-σ) = P / H := by
    dsimp [P]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have hmcast : (m : ℝ) = (q : ℝ) * (H : ℝ) := by
      simp [m, H, dirichletLConductorHeightCutoff]
    rw [show -σ = (1 - σ) + (-1) by ring, Real.rpow_add (by positivity),
      Real.rpow_neg_one, hmcast, div_eq_mul_inv]
    field_simp [ne_of_gt hqpos]
  have hweight : (q : ℝ) * ‖logCpowWeight s m‖ ≤ P * L := by
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm)
    have hw : ‖logCpowWeight s m‖ = L * (m : ℝ) ^ (-σ) := by
      rw [logCpowWeight, norm_mul, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_nonneg hL0, cpowWeight, Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
      simp only [neg_re, hsre]
    calc
      (q : ℝ) * ‖logCpowWeight s m‖ = L * ((q : ℝ) * (m : ℝ) ^ (-σ)) := by
        rw [hw]
        ring
      _ = L * (P / H) := by rw [hfactor]
      _ ≤ L * P := mul_le_mul_of_nonneg_left (div_le_self hP0 hH1) hL0
      _ = P * L := by ring
  have hbudget : (q : ℝ) * logVariationBudget s m ≤ P * (14 + 6 * L) := by
    rw [logVariationBudget, hsre]
    have hinv0 : 0 ≤ 1 / σ := by positivity
    have hinner :
        (1 / σ) / (H : ℝ) + (‖s‖ / (H : ℝ)) * (L / σ + 1 / σ ^ 2) ≤
          14 + 6 * L := by
      have hfirst : (1 / σ) / (H : ℝ) ≤ 2 :=
        (div_le_self hinv0 hH1).trans hinv
      have hinv' : σ⁻¹ ≤ 2 := by simpa only [one_div] using hinv
      have hlog : L / σ ≤ 2 * L := by
        rw [div_eq_mul_inv]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hinv' hL0
      have hparen : L / σ + 1 / σ ^ 2 ≤ 2 * L + 4 := add_le_add hlog hinv2
      have hsecond : (‖s‖ / (H : ℝ)) * (L / σ + 1 / σ ^ 2) ≤
          3 * (2 * L + 4) := by
        exact mul_le_mul hnormH hparen (by positivity) (by norm_num)
      nlinarith
    calc
      (q : ℝ) * ((m : ℝ) ^ (-σ) *
          (1 / σ + ‖s‖ * (L / σ + 1 / σ ^ 2))) =
          P * ((1 / σ) / (H : ℝ) +
            (‖s‖ / (H : ℝ)) * (L / σ + 1 / σ ^ 2)) := by
              rw [← mul_assoc, hfactor]
              ring
      _ ≤ P * (14 + 6 * L) := mul_le_mul_of_nonneg_left hinner hP0
  have htail := norm_orderedLogDerivativeSeries_sub_sum_range_le
    χ hχ s (by simpa [hsre] using hσpos) (m := m) (by omega)
  calc
    _ ≤ (q : ℝ) * (‖logCpowWeight s m‖ + logVariationBudget s m) := by
      simpa [m, s] using htail
    _ = (q : ℝ) * ‖logCpowWeight s m‖ +
        (q : ℝ) * logVariationBudget s m := by ring
    _ ≤ P * L + P * (14 + 6 * L) := add_le_add hweight hbudget
    _ = P * (14 + 7 * L) := by ring
    _ ≤ 3 * (14 + 7 * L) :=
      mul_le_mul (hP.trans he.le) le_rfl (by positivity) (by norm_num)

theorem norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {σ t : ℝ}
    (hσlower : 1 / 2 ≤ σ) (hσupper : σ ≤ 2)
    (hnear : 1 - 1 / Real.log (dirichletLConductorHeightCutoff q t) ≤ σ) :
    ‖deriv χ.LFunction (σ + I * t)‖ ≤
      64 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 := by
  let m := dirichletLConductorHeightCutoff q t
  let L : ℝ := Real.log m
  have hm : 2 ≤ m := two_le_conductorHeightCutoff χ hχ t
  have hL0 : 0 ≤ L := (log_conductorHeightCutoff_pos χ hχ t).le
  have hσpos : 0 < σ := lt_of_lt_of_le (by norm_num) hσlower
  have hseries := orderedLogDerivativeSeries_eq_deriv_LFunction_of_re_pos
    χ hχ (σ + I * t) (by simpa using hσpos)
  have hprefix := wu47_norm_derivative_prefix_le χ hχ (σ := σ) (t := t) (m := m)
    hm (by simpa [m] using hnear)
  have htail := wu47_norm_derivative_tail_le χ hχ hσlower hσupper hnear
  change ‖deriv χ.LFunction (σ + I * t)‖ ≤ 64 * (1 + L) ^ 2
  rw [← hseries]
  calc
    _ ≤ ‖orderedLogDerivativeSeries χ hχ (σ + I * t) (by simpa using hσpos) -
          ∑ k ∈ range m, logCpowWeight (σ + I * t) k * χ k‖ +
        ‖∑ k ∈ range m, logCpowWeight (σ + I * t) k * χ k‖ :=
          norm_le_norm_sub_add _ _
    _ ≤ 3 * (14 + 7 * L) + 2 * Real.exp 1 * L * (1 + L) := by
      simpa [m, L] using add_le_add htail hprefix
    _ ≤ 3 * (14 + 7 * L) + 6 * L * (1 + L) := by
      have hcoef : 2 * Real.exp 1 ≤ 6 := by
        linarith only [Real.exp_one_lt_three]
      gcongr
    _ ≤ 64 * (1 + L) ^ 2 := by
      nlinarith

end DirichletLGlobalConductorLogDerivativeBound

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLQuadraticValueAtOnePositive

open Complex Filter Topology

open ArithmeticFunction hiding log

open scoped ComplexOrder

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

lemma riemannZeta_mul_LFunction_eq_LSeries_zetaMul
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * χ.LFunction s = LSeries χ.zetaMul s := by
  rw [zetaMul, ← coe_mul, LSeries_convolution']
  · rw [χ.LFunction_eq_LSeries hs]
    congr 1
    · simp_rw [← LSeries_zeta_eq_riemannZeta hs, ← natCoe_apply]
    · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply s
  · exact LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
      ZMod.LSeriesSummable_of_one_lt_re χ hs

theorem LFunction_apply_one_nonneg_of_sq_eq_one
    {χ : DirichletCharacter ℂ N} (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    0 ≤ χ.LFunction 1 := by
  have habs : LSeries.abscissaOfAbsConv χ.zetaMul ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      fun _ hy ↦ χ.LSeriesSummable_zetaMul hy
  have hseries_pos {x : ℝ} (hx : 1 < x) : 0 < LSeries χ.zetaMul x := by
    apply LSeries.positive (zetaMul_nonneg hquad)
      (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
    exact habs.trans_lt (by exact_mod_cast hx)
  have hprod_pos {x : ℝ} (hx : 1 < x) :
      0 < ((x : ℂ) - 1) * riemannZeta x * χ.LFunction x := by
    rw [mul_assoc, riemannZeta_mul_LFunction_eq_LSeries_zetaMul χ (by simpa using hx)]
    exact mul_pos (by exact_mod_cast sub_pos.mpr hx) (hseries_pos hx)
  have hcoe_nhds : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcoe_punctured :
      Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcoe_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : (x : ℂ) ≠ 1 := by
      exact_mod_cast ne_of_gt hx
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxne
  have hlim :
      Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * riemannZeta x * χ.LFunction x)
        (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
    simpa only [Function.comp_apply, one_mul] using
      (riemannZeta_residue_one.comp hcoe_punctured).mul
        ((χ.differentiableAt_LFunction 1 (.inr hχ)).continuousAt.tendsto.comp hcoe_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (hprod_pos hx).le

theorem LFunction_apply_one_im_eq_zero_of_sq_eq_one
    {χ : DirichletCharacter ℂ N} (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    (χ.LFunction 1).im = 0 :=
  (Complex.nonneg_iff.mp (LFunction_apply_one_nonneg_of_sq_eq_one hquad hχ)).2.symm

theorem LFunction_apply_one_re_pos_of_sq_eq_one
    {χ : DirichletCharacter ℂ N} (hquad : χ ^ 2 = 1) (hχ : χ ≠ 1) :
    0 < (χ.LFunction 1).re := by
  have hnonneg := Complex.nonneg_iff.mp
    (LFunction_apply_one_nonneg_of_sq_eq_one hquad hχ)
  have him : (χ.LFunction 1).im = 0 := hnonneg.2.symm
  have hre_ne : (χ.LFunction 1).re ≠ 0 := by
    intro hre
    apply χ.LFunction_apply_one_ne_zero hχ
    apply Complex.ext
    · simpa only [zero_re] using hre
    · simpa only [zero_im] using him
  exact lt_of_le_of_ne hnonneg.1 (Ne.symm hre_ne)

end DirichletCharacter

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLRightHalfPlaneBounds

open Complex MeasureTheory Set

namespace AnalyticNumberTheory.LargeSieve

theorem tsum_nat_add_one_rpow_neg_le (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith : -σ < -1)
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-σ)) 1).mpr hbase)
  rw [hsumm.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici (1 : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -σ ≤ 0)).mono
      (Ici_subset_Ioi.2 zero_lt_one)
  have hanti' : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Ici ((1 : ℕ) : ℝ)) := by
    norm_num
    exact hanti
  have hone : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-σ))
    (1 : ℕ) hanti'
    (integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) hone)
    (fun t ht => Real.rpow_nonneg (by
      have ht' := mem_Ioi.mp ht
      norm_num at ht' ⊢
      linarith) _)
  rw [integral_Ioi_rpow_of_lt (by linarith : -σ < -1) hone] at htail
  norm_num at htail
  have hid : -1 / (-σ + 1) = 1 / (σ - 1) := by
    rw [show -σ + 1 = -(σ - 1) by ring, div_neg]
    ring
  rw [hid] at htail
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left htail 1

theorem tsum_nat_rpow_neg_le (σ : ℝ) (hσ : 1 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith : -σ < -1)
  rw [hbase.tsum_eq_zero_add]
  norm_num [Real.zero_rpow (by linarith : -σ ≠ 0)]
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    tsum_nat_add_one_rpow_neg_le σ hσ

theorem norm_dirichletLSeries_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (σ t : ℝ) (hσ : 1 < σ) :
    ‖LSeries (fun n : ℕ => χ n) (σ + Complex.I * t)‖ ≤ 1 + 1 / (σ - 1) := by
  have hs : 1 < (σ + Complex.I * t : ℂ).re := by simpa using hσ
  have hsum : Summable (LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t)) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hre : (σ + Complex.I * t : ℂ).re = σ := by simp
  have hterm (n : ℕ) :
      ‖LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t) n‖ ≤ (n : ℝ) ^ (-σ) := by
    by_cases hn : n = 0
    · simp [LSeries.term, hn, Real.zero_rpow (by linarith : -σ ≠ 0)]
    · rw [LSeries.term, ite_eq_right hn, norm_div,
        norm_natCast_cpow_of_re_ne_zero n (by rw [hre]; linarith), hre,
        Real.rpow_neg (Nat.cast_nonneg n)]
      simpa only [one_div] using
        div_le_div_of_nonneg_right (χ.norm_le_one n)
          (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  calc
    ‖LSeries (fun n : ℕ => χ n) (σ + Complex.I * t)‖
        ≤ ∑' n, ‖LSeries.term (fun n : ℕ => χ n) (σ + Complex.I * t) n‖ :=
      norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) :=
      hsum.norm.tsum_le_tsum hterm
        (Real.summable_nat_rpow.mpr (by linarith : -σ < -1))
    _ ≤ 1 + 1 / (σ - 1) := tsum_nat_rpow_neg_le σ hσ

theorem norm_dirichletLFunction_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (σ t : ℝ) (hσ : 1 < σ) :
    ‖χ.LFunction (σ + Complex.I * t)‖ ≤ 1 + 1 / (σ - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ)]
  exact norm_dirichletLSeries_le χ σ t hσ

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLGlobalNonquadraticConductorLogZeroFree

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

open DirichletLWeakStripDifferenceBound

lemma dirichletLHeightBlock_two_mul_le (t : ℝ) :
    dirichletLHeightBlock (2 * t) ≤ 2 * dirichletLHeightBlock t := by
  have hfloor : (⌊|2 * t|⌋₊ : ℝ) ≤ |2 * t| := Nat.floor_le (abs_nonneg _)
  have habs : |2 * t| = 2 * |t| := by rw [abs_mul]; norm_num
  have ht := abs_lt_heightBlock t
  have hltR : (⌊|2 * t|⌋₊ : ℝ) < 2 * dirichletLHeightBlock t := by
    calc
      (⌊|2 * t|⌋₊ : ℝ) ≤ |2 * t| := hfloor
      _ = 2 * |t| := habs
      _ < 2 * dirichletLHeightBlock t := by nlinarith
  have hltN : ⌊|2 * t|⌋₊ < 2 * dirichletLHeightBlock t := by exact_mod_cast hltR
  simpa only [dirichletLHeightBlock] using (Nat.add_one_le_iff.mpr hltN)

lemma dirichletLConductorHeightCutoff_two_mul_le_sq
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (t : ℝ) :
    dirichletLConductorHeightCutoff q (2 * t) ≤
      (dirichletLConductorHeightCutoff q t) ^ 2 := by
  let m := dirichletLConductorHeightCutoff q t
  have hm : 2 ≤ m := two_le_conductorHeightCutoff χ hχ t
  have hblock := dirichletLHeightBlock_two_mul_le t
  have htwo : dirichletLConductorHeightCutoff q (2 * t) ≤ 2 * m := by
    dsimp only [m, dirichletLConductorHeightCutoff]
    nlinarith [Nat.mul_le_mul_left q hblock]
  calc
    dirichletLConductorHeightCutoff q (2 * t) ≤ 2 * m := htwo
    _ ≤ m ^ 2 := by nlinarith

theorem norm_LFunction_ne_zero_of_nonquadratic_conductorLog
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχsq : χ ^ 2 ≠ 1)
    {β t : ℝ}
    (hβ : β ∈ Set.Ico
      (1 - 1 / (274877906944 *
        (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 9)) 1) :
    χ.LFunction (β + I * t) ≠ 0 := by
  let m : ℕ := dirichletLConductorHeightCutoff q t
  let L : ℝ := 1 + Real.log m
  let x : ℝ := 1 / (274877906944 * L ^ 9)
  have hχ : χ ≠ 1 := by
    intro h
    apply hχsq
    rw [h, one_pow]
  have hm : 2 ≤ m := by
    simpa only [m] using two_le_conductorHeightCutoff χ hχ t
  have hlogm : 0 < Real.log (m : ℝ) := by
    simpa only [m] using log_conductorHeightCutoff_pos χ hχ t
  have hL : 1 < L := by dsimp only [L]; linarith
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  have hx : 0 < x := by dsimp only [x]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    dsimp only [x]
    rw [div_le_iff₀ (show 0 < 274877906944 * L ^ 9 by positivity)]
    have hLpow : 1 ≤ L ^ 9 := one_le_pow₀ hL.le
    nlinarith
  have hxlog : x ≤ 1 / Real.log m := by
    apply one_div_le_one_div_of_le hlogm
    calc
      Real.log (m : ℝ) ≤ L := by dsimp only [L]; linarith
      _ = L ^ 1 := by ring
      _ ≤ L ^ 9 := pow_le_pow_right₀ hL.le (by norm_num)
      _ ≤ 274877906944 * L ^ 9 :=
        le_mul_of_one_le_left (pow_nonneg hL0.le 9) (by norm_num)
  have hσ : 1 < 1 + x := by linarith
  have hσtwo : 1 + x ≤ 2 := by linarith
  have hχsqvalue :
      ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ ≤ 64 * L := by
    let m₂ := dirichletLConductorHeightCutoff q (2 * t)
    have hm₂ : 2 ≤ m₂ := by
      simpa only [m₂] using two_le_conductorHeightCutoff (χ ^ 2) hχsq (2 * t)
    have hlogm₂ : 0 < Real.log (m₂ : ℝ) := Real.log_pos (by exact_mod_cast hm₂)
    have hm₂m : m₂ ≤ m ^ 2 := by
      simpa only [m₂, m] using
        dirichletLConductorHeightCutoff_two_mul_le_sq χ hχ t
    have hlogle : Real.log (m₂ : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      calc
        Real.log (m₂ : ℝ) ≤ Real.log ((m : ℕ) ^ 2 : ℕ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm₂))
            (by exact_mod_cast hm₂m)
        _ = 2 * Real.log (m : ℝ) := by
          push_cast
          rw [Real.log_pow]
          norm_num
    have hnear₂ : 1 - 1 / Real.log m₂ ≤ 1 + x := by
      have : 0 < 1 / Real.log m₂ := one_div_pos.mpr hlogm₂
      linarith
    have hv :=
      norm_LFunction_le_thirtytwo_mul_one_add_log_conductorHeightCutoff
        (χ ^ 2) hχsq (σ := 1 + x) (t := 2 * t)
        (by linarith) hσtwo (by simpa only [m₂] using hnear₂)
    calc
      ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖
          ≤ 32 * (1 + Real.log m₂) := by
            convert hv using 1; push_cast; ring
      _ ≤ 64 * L := by
        dsimp only [L]
        nlinarith
  have htriv : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 2 / x := by
    rw [DirichletCharacter.LFunctionTrivChar]
    calc
      ‖(1 : DirichletCharacter ℂ q).LFunction (1 + x)‖ ≤ 1 + 1 / x := by
        convert norm_dirichletLFunction_le
          (1 : DirichletCharacter ℂ q) (1 + x) 0 hσ using 1 <;> norm_num
      _ ≤ 2 / x := by
        rw [le_div_iff₀ hx]
        field_simp [ne_of_gt hx]
        linarith
  have hprod : 1 ≤
      ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
        ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
        ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := by
    have hp := χ.norm_LFunction_product_ge_one hx t
    convert (show 1 ≤
        ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + 2 * I * t)‖ by
        simpa only [norm_mul, norm_pow] using hp) using 1; ring
  have hmajor : 1 ≤
      (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L) := by
    calc
      1 ≤ ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := hprod
      _ ≤ (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L) := by
        gcongr
  have hlower : x ^ 3 ≤ 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := by
    have hs := mul_le_mul_of_nonneg_left hmajor (pow_nonneg hx.le 3)
    calc
      x ^ 3 = x ^ 3 * 1 := by ring
      _ ≤ x ^ 3 * ((2 / x) ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L)) := hs
      _ = 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := by
        field_simp [ne_of_gt hx]
        ring
  intro hzero
  have hβleft : 1 - x ≤ β := by simpa only [x, L, m] using hβ.1
  have hβlower : 1 / 2 ≤ β := by linarith
  have hβright : β < 1 + x := by linarith [hβ.2]
  have hdiff :
      ‖χ.LFunction (((1 + x : ℝ) : ℂ) + t * I) -
          χ.LFunction ((β : ℂ) + t * I)‖ ≤
        (64 * L ^ 2) * (1 + x - β) := by
    rw [← integral_deriv_LFunction_eq_sub χ hχ β (1 + x) t]
    convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
    · congr
      rw [abs_eq_self.mpr (sub_nonneg.mpr hβright.le)]
    · intro σ hσpath
      rw [uIoc_of_le hβright.le, mem_Ioc] at hσpath
      have hnear : 1 - 1 / Real.log m ≤ σ := by
        have : 1 - 1 / Real.log m ≤ 1 - x := by linarith
        exact this.trans (hβleft.trans hσpath.1.le)
      have hd :=
        norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
          χ hχ (σ := σ) (t := t)
          (hβlower.trans hσpath.1.le) (hσpath.2.trans hσtwo)
          (by simpa only [m] using hnear)
      convert hd using 1; ring
  have hright : ‖χ.LFunction (1 + x + I * t)‖ ≤ 128 * L ^ 2 * x := by
    have hzero' : χ.LFunction (β + t * I) = 0 := by
      convert hzero using 1; ring
    rw [hzero', sub_zero] at hdiff
    have harg : (((1 + x : ℝ) : ℂ) + t * I) = 1 + x + I * t := by
      push_cast
      ring
    rw [harg] at hdiff
    calc
      ‖χ.LFunction (1 + x + I * t)‖ ≤ (64 * L ^ 2) * (1 + x - β) := hdiff
      _ ≤ (64 * L ^ 2) * (2 * x) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 128 * L ^ 2 * x := by ring
  have hcontr : x ^ 3 ≤ 512 * 128 ^ 4 * L ^ 9 * x ^ 4 := by
    calc
      x ^ 3 ≤ 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := hlower
      _ ≤ 512 * L * (128 * L ^ 2 * x) ^ 4 := by gcongr
      _ = 512 * 128 ^ 4 * L ^ 9 * x ^ 4 := by ring
  have hpay : 512 * 128 ^ 4 * L ^ 9 * x ^ 4 = x ^ 3 / 2 := by
    dsimp only [x]
    field_simp [ne_of_gt hL0]
    ring
  rw [hpay] at hcontr
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  linarith

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLNonquadraticConductorLogRectangle

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

noncomputable def dirichletLNonquadraticConductorLogHeightBlock (T : ℝ) : ℕ :=
  ⌊T⌋₊ + 1

noncomputable def dirichletLNonquadraticConductorLogCutoff (q : ℕ) (T : ℝ) : ℕ :=
  q * dirichletLNonquadraticConductorLogHeightBlock T

noncomputable def dirichletLNonquadraticConductorLogLeftEdge (q : ℕ) (T : ℝ) : ℝ :=
  1 - 1 / (274877906944 *
    (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 9)

noncomputable def dirichletLNonquadraticConductorLogRectangle (q : ℕ) (T : ℝ) : Set ℂ :=
  ((dirichletLNonquadraticConductorLogLeftEdge q T : ℂ) - I * T).Rectangle
    (2 + I * T)

lemma dirichletLHeightBlock_le_fixedHeightBlock {t T : ℝ} (ht : |t| ≤ T) :
    dirichletLHeightBlock t ≤ dirichletLNonquadraticConductorLogHeightBlock T := by
  unfold dirichletLHeightBlock dirichletLNonquadraticConductorLogHeightBlock
  exact Nat.add_le_add_right (Nat.floor_mono ht) 1

lemma dirichletLConductorHeightCutoff_le_fixedHeightCutoff
    {q : ℕ} {t T : ℝ} (ht : |t| ≤ T) :
    dirichletLConductorHeightCutoff q t ≤
      dirichletLNonquadraticConductorLogCutoff q T := by
  unfold dirichletLConductorHeightCutoff dirichletLNonquadraticConductorLogCutoff
  exact Nat.mul_le_mul_left q (dirichletLHeightBlock_le_fixedHeightBlock ht)

lemma four_le_dirichletLNonquadraticConductorLogCutoff
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    4 ≤ dirichletLNonquadraticConductorLogCutoff q T := by
  have hfloor : 3 ≤ ⌊T⌋₊ := Nat.le_floor hT
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  unfold dirichletLNonquadraticConductorLogCutoff
  have hblock : 4 ≤ dirichletLNonquadraticConductorLogHeightBlock T := by
    unfold dirichletLNonquadraticConductorLogHeightBlock
    omega
  nlinarith

theorem one_half_lt_dirichletLNonquadraticConductorLogLeftEdge
    {q : ℕ} [NeZero q] {T : ℝ} (hT : 3 ≤ T) :
    (1 / 2 : ℝ) < dirichletLNonquadraticConductorLogLeftEdge q T := by
  let M := dirichletLNonquadraticConductorLogCutoff q T
  let L : ℝ := 1 + Real.log M
  have hM : 4 ≤ M := by
    simpa only [M] using four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hlogM : 0 < Real.log (M : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hL : 1 < L := by dsimp only [L]; linarith
  have hLpow : 1 ≤ L ^ 9 := one_le_pow₀ hL.le
  have hden : (2 : ℝ) < 274877906944 * L ^ 9 := by nlinarith
  have hwidth : 1 / (274877906944 * L ^ 9) < (1 / 2 : ℝ) :=
    one_div_lt_one_div_of_lt (by norm_num) hden
  dsimp only [dirichletLNonquadraticConductorLogLeftEdge, L, M] at hwidth ⊢
  linarith

theorem LFunction_ne_zero_on_nonquadratic_conductorLogRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) :
    ∀ s ∈ dirichletLNonquadraticConductorLogRectangle q T, χ.LFunction s ≠ 0 := by
  intro s hs
  have hχ : χ ≠ 1 := by
    intro hχ
    apply hχsq
    rw [hχ, one_pow]
  have hcoords :
      s.re ∈ Set.uIcc (dirichletLNonquadraticConductorLogLeftEdge q T) 2 ∧
        s.im ∈ Set.uIcc (-T) T := by
    rw [dirichletLNonquadraticConductorLogRectangle, Complex.Rectangle,
      Complex.mem_reProdIm] at hs
    simpa using hs
  have hTnonneg : 0 ≤ T := by linarith
  have hleft : (1 / 2 : ℝ) < dirichletLNonquadraticConductorLogLeftEdge q T :=
    one_half_lt_dirichletLNonquadraticConductorLogLeftEdge hT
  have hM : 4 ≤ dirichletLNonquadraticConductorLogCutoff q T :=
    four_le_dirichletLNonquadraticConductorLogCutoff hT
  have hlogM : 0 < Real.log (dirichletLNonquadraticConductorLogCutoff q T : ℝ) :=
    Real.log_pos (by exact_mod_cast (show
      1 < dirichletLNonquadraticConductorLogCutoff q T by omega))
  have hleftOne : dirichletLNonquadraticConductorLogLeftEdge q T < 1 := by
    unfold dirichletLNonquadraticConductorLogLeftEdge
    have : 0 < 1 / (274877906944 *
        (1 + Real.log (dirichletLNonquadraticConductorLogCutoff q T)) ^ 9) := by
      positivity
    linarith
  rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hcoords
  by_cases hre : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hre
  · have hrelt : s.re < 1 := lt_of_not_ge hre
    have himabs : |s.im| ≤ T := (abs_le).2 hcoords.2
    let m := dirichletLConductorHeightCutoff q s.im
    let M := dirichletLNonquadraticConductorLogCutoff q T
    let Lm : ℝ := 1 + Real.log m
    let LM : ℝ := 1 + Real.log M
    have hm : 2 ≤ m := by
      simpa only [m] using two_le_conductorHeightCutoff χ hχ s.im
    have hmM : m ≤ M := by
      simpa only [m, M] using
        dirichletLConductorHeightCutoff_le_fixedHeightCutoff himabs
    have hlogm : 0 < Real.log (m : ℝ) := by
      simpa only [m] using log_conductorHeightCutoff_pos χ hχ s.im
    have hlogle : Real.log (m : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm))
        (by exact_mod_cast hmM)
    have hLm : 0 < Lm := by dsimp only [Lm]; linarith
    have hLM : 0 < LM := by dsimp only [LM]; linarith
    have hpowle : Lm ^ 9 ≤ LM ^ 9 := by
      apply pow_le_pow_left₀ hLm.le
      · dsimp only [Lm, LM]
        linarith
    have hdenle : 274877906944 * Lm ^ 9 ≤ 274877906944 * LM ^ 9 := by
      gcongr
    have hlocalden : 0 < (274877906944 : ℝ) * Lm ^ 9 := by positivity
    have hwidth : 1 / (274877906944 * LM ^ 9) ≤
        1 / (274877906944 * Lm ^ 9) :=
      one_div_le_one_div_of_le hlocalden hdenle
    have hsre : s.re ∈ Set.Ico
        (1 - 1 / (274877906944 *
          (1 + Real.log (dirichletLConductorHeightCutoff q s.im)) ^ 9)) 1 := by
      refine ⟨?_, hrelt⟩
      have hfixed := (sub_le_sub_left hwidth 1).trans hcoords.1.1
      simpa only [dirichletLNonquadraticConductorLogLeftEdge, LM, Lm, M, m] using hfixed
    have hzero := norm_LFunction_ne_zero_of_nonquadratic_conductorLog χ hχsq hsre
    have hsrepr : ((s.re : ℂ) + I * s.im) = s := by
      apply Complex.ext <;> simp
    simpa only [hsrepr] using hzero

theorem logDerivative_holomorphicOn_nonquadratic_conductorLogRectangle
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T : ℝ}
    (hχsq : χ ^ 2 ≠ 1) (hT : 3 ≤ T) :
    HolomorphicOn (fun s => deriv χ.LFunction s / χ.LFunction s)
      (dirichletLNonquadraticConductorLogRectangle q T) := by
  have hχ : χ ≠ 1 := by
    intro hχ
    apply hχsq
    rw [hχ, one_pow]
  have hL : Differentiable ℂ χ.LFunction :=
    DirichletCharacter.differentiable_LFunction hχ
  exact hL.deriv.differentiableOn.div hL.differentiableOn
    (LFunction_ne_zero_on_nonquadratic_conductorLogRectangle χ hχsq hT)

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLGlobalNonquadraticConductorLogDerivative

open Complex Set

namespace AnalyticNumberTheory.LargeSieve

open DirichletLGlobalConductorLogValueBound

open DirichletLGlobalConductorLogDerivativeBound

open DirichletLWeakStripDifferenceBound

private lemma wu121_nonquadraticConductorLogWidth_bounds {m : ℕ}
    (hlogm : 0 < Real.log (m : ℝ)) :
    let L : ℝ := 1 + Real.log m
    let x : ℝ := 1 / (4398046511104 * L ^ 9)
    0 < x ∧ x ≤ 1 / 2 ∧ x ≤ 1 / Real.log m := by
  let L : ℝ := 1 + Real.log m
  have hL : 1 < L := by dsimp only [L]; linarith only [hlogm]
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  have hLpow : 1 ≤ L ^ 9 := one_le_pow₀ hL.le
  have hden : L ≤ 4398046511104 * L ^ 9 := by
    calc
      L = L ^ 1 := by ring
      _ ≤ L ^ 9 := pow_le_pow_right₀ hL.le (by norm_num)
      _ ≤ 4398046511104 * L ^ 9 :=
        le_mul_of_one_le_left (pow_nonneg hL0.le 9) (by norm_num)
  refine ⟨by positivity, ?_, ?_⟩
  · apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
    change 2 ≤ 4398046511104 * L ^ 9
    linarith only [hLpow]
  · apply one_div_le_one_div_of_le hlogm
    change Real.log (m : ℝ) ≤ 4398046511104 * L ^ 9
    have hlogL : Real.log (m : ℝ) ≤ L := by dsimp only [L]; linarith
    exact hlogL.trans hden

theorem norm_LFunction_lower_of_nonquadratic_conductorLog
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχsq : χ ^ 2 ≠ 1)
    {β t : ℝ}
    (hβ : β ∈ Set.Ico
      (1 - 1 / (4398046511104 *
        (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 9)) 1) :
    128 * (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 2 *
        (1 / (4398046511104 *
          (1 + Real.log (dirichletLConductorHeightCutoff q t)) ^ 9)) ≤
      ‖χ.LFunction (β + I * t)‖ := by
  let m : ℕ := dirichletLConductorHeightCutoff q t
  let L : ℝ := 1 + Real.log m
  let x : ℝ := 1 / (4398046511104 * L ^ 9)
  have hχ : χ ≠ 1 := by
    intro h
    apply hχsq
    rw [h, one_pow]
  have hm : 2 ≤ m := by
    simpa only [m] using two_le_conductorHeightCutoff χ hχ t
  have hlogm : 0 < Real.log (m : ℝ) := by
    simpa only [m] using log_conductorHeightCutoff_pos χ hχ t
  have hL : 1 < L := by dsimp only [L]; linarith
  have hL0 : 0 < L := lt_trans zero_lt_one hL
  have hwidth := wu121_nonquadraticConductorLogWidth_bounds hlogm
  have hx : 0 < x := hwidth.1
  have hxhalf : x ≤ 1 / 2 := hwidth.2.1
  have hxlog : x ≤ 1 / Real.log m := hwidth.2.2
  have hσ : 1 < 1 + x := by linarith
  have hσtwo : 1 + x ≤ 2 := by linarith
  have hχsqvalue :
      ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ ≤ 64 * L := by
    let m₂ := dirichletLConductorHeightCutoff q (2 * t)
    have hm₂ : 2 ≤ m₂ := by
      simpa only [m₂] using two_le_conductorHeightCutoff (χ ^ 2) hχsq (2 * t)
    have hlogm₂ : 0 < Real.log (m₂ : ℝ) := Real.log_pos (by exact_mod_cast hm₂)
    have hm₂m : m₂ ≤ m ^ 2 := by
      simpa only [m₂, m] using
        dirichletLConductorHeightCutoff_two_mul_le_sq χ hχ t
    have hlogle : Real.log (m₂ : ℝ) ≤ 2 * Real.log (m : ℝ) := by
      calc
        Real.log (m₂ : ℝ) ≤ Real.log ((m : ℕ) ^ 2 : ℕ) :=
          Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm₂))
            (by exact_mod_cast hm₂m)
        _ = 2 * Real.log (m : ℝ) := by
          push_cast
          rw [Real.log_pow]
          norm_num
    have hnear₂ : 1 - 1 / Real.log m₂ ≤ 1 + x := by
      have : 0 < 1 / Real.log m₂ := one_div_pos.mpr hlogm₂
      linarith
    have hv :=
      norm_LFunction_le_thirtytwo_mul_one_add_log_conductorHeightCutoff
        (χ ^ 2) hχsq (σ := 1 + x) (t := 2 * t)
        (by linarith) hσtwo (by simpa only [m₂] using hnear₂)
    calc
      ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖
          ≤ 32 * (1 + Real.log m₂) := by
            convert hv using 1; push_cast; ring
      _ ≤ 64 * L := by
        dsimp only [L]
        nlinarith
  have htriv : ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ≤ 2 / x := by
    rw [DirichletCharacter.LFunctionTrivChar]
    calc
      ‖(1 : DirichletCharacter ℂ q).LFunction (1 + x)‖ ≤ 1 + 1 / x := by
        convert norm_dirichletLFunction_le
          (1 : DirichletCharacter ℂ q) (1 + x) 0 hσ using 1 <;> norm_num
      _ ≤ 2 / x := by
        rw [le_div_iff₀ hx]
        field_simp [ne_of_gt hx]
        linarith
  have hprod : 1 ≤
      ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
        ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
        ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := by
    have hp := χ.norm_LFunction_product_ge_one hx t
    convert (show 1 ≤
        ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + 2 * I * t)‖ by
        simpa only [norm_mul, norm_pow] using hp) using 1; ring
  have hmajor : 1 ≤
      (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L) := by
    calc
      1 ≤ ‖DirichletCharacter.LFunctionTrivChar q (1 + x)‖ ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 *
          ‖(χ ^ 2).LFunction (1 + x + I * (2 * t))‖ := hprod
      _ ≤ (2 / x) ^ 3 * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L) := by
        gcongr
  have hlower : x ^ 3 ≤ 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := by
    have hs := mul_le_mul_of_nonneg_left hmajor (pow_nonneg hx.le 3)
    calc
      x ^ 3 = x ^ 3 * 1 := by ring
      _ ≤ x ^ 3 * ((2 / x) ^ 3 *
          ‖χ.LFunction (1 + x + I * t)‖ ^ 4 * (64 * L)) := hs
      _ = 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := by
        field_simp [ne_of_gt hx]
        ring
  have hβleft : 1 - x ≤ β := by simpa only [x, L, m] using hβ.1
  have hβlower : 1 / 2 ≤ β := by linarith
  have hβright : β < 1 + x := by linarith [hβ.2]
  have hdiff :
      ‖χ.LFunction (((1 + x : ℝ) : ℂ) + t * I) -
          χ.LFunction ((β : ℂ) + t * I)‖ ≤
        (64 * L ^ 2) * (1 + x - β) := by
    rw [← integral_deriv_LFunction_eq_sub χ hχ β (1 + x) t]
    convert intervalIntegral.norm_integral_le_of_norm_le_const ?_ using 1
    · congr
      rw [abs_eq_self.mpr (sub_nonneg.mpr hβright.le)]
    · intro σ hσpath
      rw [uIoc_of_le hβright.le, mem_Ioc] at hσpath
      have hnear : 1 - 1 / Real.log m ≤ σ := by
        have : 1 - 1 / Real.log m ≤ 1 - x := by linarith
        exact this.trans (hβleft.trans hσpath.1.le)
      have hd :=
        norm_deriv_LFunction_le_sixtyfour_mul_one_add_log_sq_conductorHeightCutoff
          χ hχ (σ := σ) (t := t)
          (hβlower.trans hσpath.1.le) (hσpath.2.trans hσtwo)
          (by simpa only [m] using hnear)
      convert hd using 1; ring
  have hdiff' :
      ‖χ.LFunction (1 + x + I * t) - χ.LFunction (β + I * t)‖ ≤
        128 * L ^ 2 * x := by
    have harg₁ : (((1 + x : ℝ) : ℂ) + t * I) = 1 + x + I * t := by
      push_cast
      ring
    have hargβ : ((β : ℂ) + t * I) = β + I * t := by
      ring
    rw [harg₁, hargβ] at hdiff
    calc
      _ ≤ (64 * L ^ 2) * (1 + x - β) := hdiff
      _ ≤ (64 * L ^ 2) * (2 * x) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 128 * L ^ 2 * x := by ring
  change 128 * L ^ 2 * x ≤ ‖χ.LFunction (β + I * t)‖
  by_contra hnot
  have hleft : ‖χ.LFunction (β + I * t)‖ < 128 * L ^ 2 * x := lt_of_not_ge hnot
  have hright : ‖χ.LFunction (1 + x + I * t)‖ < 256 * L ^ 2 * x := by
    calc
      ‖χ.LFunction (1 + x + I * t)‖ ≤
          ‖χ.LFunction (1 + x + I * t) - χ.LFunction (β + I * t)‖ +
            ‖χ.LFunction (β + I * t)‖ := by
              simpa only [sub_add_cancel] using norm_add_le
                (χ.LFunction (1 + x + I * t) - χ.LFunction (β + I * t))
                (χ.LFunction (β + I * t))
      _ < 128 * L ^ 2 * x + 128 * L ^ 2 * x := add_lt_add_of_le_of_lt hdiff' hleft
      _ = 256 * L ^ 2 * x := by ring
  have hpow : ‖χ.LFunction (1 + x + I * t)‖ ^ 4 <
      (256 * L ^ 2 * x) ^ 4 :=
    pow_lt_pow_left₀ hright (norm_nonneg _) (by norm_num)
  have hcontr : x ^ 3 < 512 * 256 ^ 4 * L ^ 9 * x ^ 4 := by
    calc
      x ^ 3 ≤ 512 * L * ‖χ.LFunction (1 + x + I * t)‖ ^ 4 := hlower
      _ < 512 * L * (256 * L ^ 2 * x) ^ 4 :=
        mul_lt_mul_of_pos_left hpow (by positivity)
      _ = 512 * 256 ^ 4 * L ^ 9 * x ^ 4 := by ring
  have hpay : 512 * 256 ^ 4 * L ^ 9 * x ^ 4 = x ^ 3 / 2 := by
    dsimp only [x]
    field_simp [ne_of_gt hL0]
    ring
  rw [hpay] at hcontr
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  linarith

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.Analysis.LogGridEstimates

open MeasureTheory Set

open scoped BigOperators

namespace MathlibNt.Analysis.LogGridEstimates

theorem reciprocal_variation {c d l e : ℝ} (hl : 0 < l) (hc : l ≤ c)
    (hcd : c ≤ d) (he : 0 ≤ e) (hdelta : d - c ≤ e * (l * l)) :
    0 ≤ 1 / c - 1 / d ∧ 1 / c - 1 / d ≤ e := by
  have hc0 := hl.trans_le hc
  have hd0 := hc0.trans_le hcd
  have hprod : l * l ≤ c * d := mul_le_mul hc (hc.trans hcd) hl.le hc0.le
  rw [show 1 / c - 1 / d = (d - c) / (c * d) by
    simpa only [one_div] using inv_sub_inv hc0.ne' hd0.ne']
  exact ⟨div_nonneg (sub_nonneg.mpr hcd) (mul_pos hc0 hd0).le,
    (div_le_iff₀ (mul_pos hc0 hd0)).mpr
      (hdelta.trans (mul_le_mul_of_nonneg_left hprod he))⟩

end MathlibNt.Analysis.LogGridEstimates

end

section

-- Source: MathlibNt.AnalyticNumberTheory.DirichletL.DirichletLFoundation

open Complex

open ArithmeticFunction hiding log



namespace DirichletCharacter

variable {q : ℕ} [NeZero q]

lemma LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ => (χ n : ℂ)) * (fun n : ℕ => (vonMangoldt n : ℂ))) s = -deriv (LFunction χ) s / LFunction χ s := by
  rw [deriv_LFunction_eq_deriv_LSeries χ hs, LFunction_eq_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

end DirichletCharacter

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Counting

namespace MathlibNt.Wu2008DoubleSieve

open scoped ArithmeticFunction.Omega Classical

noncomputable def wuPrimeComplements (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter
    (fun p => p.Prime ∧ 0 < N - p ∧ Ω (N - p) ≤ 2)

theorem mem_wuPrimeComplements {N p : ℕ} :
    p ∈ wuPrimeComplements N ↔
      p ≤ N ∧ p.Prime ∧ 0 < N - p ∧ Ω (N - p) ≤ 2 := by
  simp only [wuPrimeComplements, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

end MathlibNt.Wu2008DoubleSieve

end

section

-- Source: TerminalERadical

noncomputable section

namespace TerminalE

open Real

def radical : ℝ := sqrt 15

theorem radical_pos : 0 < radical := by unfold radical; positivity

theorem radical_sq : radical^2=15 := by unfold radical; exact sq_sqrt (by norm_num)

end TerminalE

end

end
