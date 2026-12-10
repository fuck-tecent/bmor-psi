import Mathlib
import Lib.Speed
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta

noncomputable section

namespace Conjectures.Goldbach.Maier1985.PrimeBounds

open Real Set Filter Topology MeasureTheory Finset

/-! ### Prime Counting Function and Elementary Bounds -/

def primeCount (x : ℝ) : ℕ :=
  ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime).card

lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    le_trans (Real.log_le_sub_one_of_pos hsq) (by linarith)
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have h := Real.log_pow (Real.sqrt x) 2
    rw [Real.sq_sqrt hx.le] at h
    push_cast at h
    exact h
  linarith

lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 4 * x := by
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h := log_le_two_sqrt hx0
  have hsq : (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by nlinarith
  have h2 : (2 * Real.sqrt x) ^ 2 = 4 * x := by
    rw [mul_pow, Real.sq_sqrt hx0.le]; ring
  linarith

lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) : (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hsq1 : 1 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have h1 := log_sq_le_four_mul hsq1
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    have h := Real.log_pow (Real.sqrt x) 2
    rw [Real.sq_sqrt hx0.le] at h
    push_cast at h
    exact h
  rw [h2, mul_pow]
  linarith

lemma log_cube_le_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 3 ≤ 216 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  set y := x ^ (1 / 6 : ℝ)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hlogx : Real.log x = 6 * Real.log y := by
    dsimp only [y]
    rw [Real.log_rpow hx0]
    ring
  have hlogy : Real.log y ≤ y := le_trans (Real.log_le_sub_one_of_pos hy0) (by linarith)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogx_le : Real.log x ≤ 6 * y := by linarith
  have hcube : (Real.log x) ^ 3 ≤ (6 * y) ^ 3 :=
    pow_le_pow_left₀ hlogx_nonneg hlogx_le 3
  have hy3 : y ^ 3 = Real.sqrt x := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    congr 1; norm_num
  rw [mul_pow, hy3] at hcube
  linarith

lemma rpow_one_third_le_sqrt {x : ℝ} (hx : 1 ≤ x) : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma log_three_halves_ge_one_third : (1 / 3 : ℝ) ≤ Real.log (3 / 2 : ℝ) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h
  exact h

/-! ### Chebyshev Theta and Prime Counting Asymptotics under RH -/

lemma theta_sum_Icc_zero (t : ℝ) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then Real.log (k : ℝ) else 0)) = Chebyshev.theta t := by
  rw [Chebyshev.theta, Finset.sum_filter]
  have hIcc : Finset.Icc (0 : ℕ) ⌊t⌋₊ = insert 0 (Finset.Ioc 0 ⌊t⌋₊) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp only [Nat.not_prime_zero, ↓reduceIte, zero_add]

lemma theta_asymp_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  refine ⟨1000, by norm_num, fun x hx => ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogx : (1 / 2 : ℝ) < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  by_cases h73 : (73.2 : ℝ) ≤ x
  · have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH x h73
    rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev] at hpsi
    have hdiff := Conjectures.Goldbach.ExplicitPsiSubTheta x hx
    dsimp only at hdiff
    rw [Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev,
      Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev] at hdiff
    have htri : |Chebyshev.theta x - x| ≤
        |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
      have h1 : Chebyshev.theta x - x = (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by
        ring
      rw [h1]
      calc |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)|
          ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
        _ = |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
            rw [abs_of_nonneg hdiff.1]
    have hpi : 1 / (8 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have hpsi_le : |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 := by
      calc |Chebyshev.psi x - x|
          ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := hpsi
        _ = Real.sqrt x * (Real.log x) ^ 2 * (1 / (8 * Real.pi)) := by ring
        _ ≤ Real.sqrt x * (Real.log x) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hpi (by positivity)
        _ = Real.sqrt x * (Real.log x) ^ 2 := mul_one _
    have h1 : Real.log 4 * Real.sqrt x ≤ 8 * Real.sqrt x * (Real.log x) ^ 2 := by
      have hsq : 1 / 4 ≤ (Real.log x) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg x]
    have h2 : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ 4 * Real.sqrt x * (Real.log x) ^ 2 := by
      have h3 : x ^ (1 / 3 : ℝ) ≤ Real.sqrt x := rpow_one_third_le_sqrt (by linarith)
      have hl : Real.log x ≤ 2 * (Real.log x) ^ 2 := by nlinarith
      calc 2 * x ^ (1 / 3 : ℝ) * Real.log x
          ≤ 2 * Real.sqrt x * Real.log x := by
            have := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2))
              (by linarith : 0 ≤ Real.log x)
            linarith
        _ ≤ 2 * Real.sqrt x * (2 * (Real.log x) ^ 2) :=
            mul_le_mul_of_nonneg_left hl (by positivity)
        _ = 4 * Real.sqrt x * (Real.log x) ^ 2 := by ring
    linarith [hdiff.2]
  · have hx_lt : x < 73.2 := lt_of_not_ge h73
    have hth0 : 0 ≤ Chebyshev.theta x := Chebyshev.theta_nonneg x
    have hth_le : Chebyshev.theta x ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x (by linarith)
    have habs : |Chebyshev.theta x - x| ≤ 220 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hsqx : 1 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hlog_sq : 1 / 4 ≤ (Real.log x) ^ 2 := by nlinarith
    have hbot : 250 ≤ 1000 * Real.sqrt x * (Real.log x) ^ 2 := by nlinarith
    linarith

lemma primeCount_eq_theta_abel {x : ℝ} (hx : 2 ≤ x) :
    (primeCount x : ℝ) =
      Chebyshev.theta x / Real.log x +
      ∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have ha0 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hab : (3 / 2 : ℝ) ≤ x := by linarith
  have hderiv : ∀ t ∈ Set.Icc (3 / 2 : ℝ) x,
      HasDerivAt f (-1 / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log t :=
      lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
        (Real.log_le_log (by norm_num) ht.1)
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
    have h2 := h1.inv hlog_pos.ne'
    convert h2 using 1
    · ext u; simp only [f, one_div, Pi.inv_apply]
    · field_simp [ht0.ne', hlog_pos.ne']
  have hdiff : ∀ t ∈ Set.Icc (3 / 2 : ℝ) x, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hContDeriv : ContinuousOn (fun t : ℝ => -1 / (t * (Real.log t) ^ 2))
      (Set.Icc (3 / 2 : ℝ) x) := by
    apply ContinuousOn.div continuousOn_const
    · refine continuousOn_id.mul ?_
      exact (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 2
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlog_pos : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
          (Real.log_le_log (by norm_num) ht.1)
      exact mul_ne_zero ht0.ne' (pow_ne_zero 2 hlog_pos.ne')
  have hIntDeriv : IntegrableOn (deriv f) (Set.Icc (3 / 2 : ℝ) x) volume := by
    refine (hContDeriv.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact ((hderiv t ht).deriv).symm
  have habel := sum_mul_eq_sub_sub_integral_mul c ha0 hab hdiff hIntDeriv
  have hfl32 : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hLHS : ∑ k ∈ Finset.Ioc ⌊(3 / 2 : ℝ)⌋₊ ⌊x⌋₊, f (k : ℝ) * c k = (primeCount x : ℝ) := by
    rw [hfl32]
    unfold primeCount
    have hIcc : (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime =
        (Finset.Ioc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨hp.one_lt, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨le_of_lt h1, h2⟩, hp⟩
    rw [hIcc, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
      have hlogp : Real.log (k : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (by linarith))
      simp only [f, c, hp, ↓reduceIte, Nat.cast_one]
      field_simp [hlogp]
    · simp only [c, hp, ↓reduceIte, mul_zero]
  have hSumA : ∑ k ∈ Finset.Icc 0 ⌊(3 / 2 : ℝ)⌋₊, c k = 0 := by
    rw [hfl32]
    rw [Finset.sum_Icc_succ_top (by norm_num : 0 ≤ 1), Finset.Icc_self, Finset.sum_singleton]
    norm_num [c, Nat.not_prime_zero, Nat.not_prime_one]
  have hIntEq : ∫ t in Set.Ioc (3 / 2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      -∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have htIcc : t ∈ Set.Icc (3 / 2 : ℝ) x := ⟨le_of_lt ht.1, ht.2⟩
    dsimp only
    rw [(hderiv t htIcc).deriv, theta_sum_Icc_zero t]
    ring
  rw [hLHS, hSumA, mul_zero, sub_zero, theta_sum_Icc_zero x, hIntEq] at habel
  dsimp only [f] at habel
  rw [one_div_mul_eq_div] at habel
  linarith

lemma integral_inv_log_sq_bound {x : ℝ} (hx : 4 ≤ x) :
    ∫ t in Set.Ioc (3 / 2 : ℝ) x, 1 / (Real.log t) ^ 2 ≤ 300 * x / (Real.log x) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hsq_ge2 : (2 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; linarith
  have hsq_le : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left hx0.le]; nlinarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hCont : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Icc (3 / 2 : ℝ) x) := by
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 2
    · intro t ht
      have hlp : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
          (Real.log_le_log (by norm_num) ht.1)
      exact pow_ne_zero 2 hlp.ne'
  have hIntAll : IntegrableOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (Set.Ioc (3 / 2 : ℝ) x) volume :=
    hCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hunion : Set.Ioc (3 / 2 : ℝ) x = Set.Ioc (3 / 2 : ℝ) (Real.sqrt x) ∪ Set.Ioc (Real.sqrt x) x :=
    (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hsq_le).symm
  have hInt1 : IntegrableOn (fun t : ℝ => 1 / (Real.log t) ^ 2)
      (Set.Ioc (3 / 2 : ℝ) (Real.sqrt x)) volume :=
    hIntAll.mono_set (Set.Ioc_subset_Ioc_right hsq_le)
  have hInt2 : IntegrableOn (fun t : ℝ => 1 / (Real.log t) ^ 2)
      (Set.Ioc (Real.sqrt x) x) volume :=
    hIntAll.mono_set (Set.Ioc_subset_Ioc_left (by linarith))
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hInt1 hInt2]
  have hB1 : ∫ t in Set.Ioc (3 / 2 : ℝ) (Real.sqrt x), 1 / (Real.log t) ^ 2 ≤ 9 * Real.sqrt x := by
    have hle : ∫ t in Set.Ioc (3 / 2 : ℝ) (Real.sqrt x), 1 / (Real.log t) ^ 2 ≤
        ∫ _t in Set.Ioc (3 / 2 : ℝ) (Real.sqrt x), (9 : ℝ) := by
      apply setIntegral_mono_on hInt1 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro t ht
      have hlogt : (1 / 3 : ℝ) ≤ Real.log t :=
        le_trans log_three_halves_ge_one_third (Real.log_le_log (by norm_num) (le_of_lt ht.1))
      have hsq : (1 / 9 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hval : ∫ _t in Set.Ioc (3 / 2 : ℝ) (Real.sqrt x), (9 : ℝ) = (Real.sqrt x - 3 / 2) * 9 := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    linarith
  have hB2 : ∫ t in Set.Ioc (Real.sqrt x) x, 1 / (Real.log t) ^ 2 ≤ 4 * x / (Real.log x) ^ 2 := by
    have hle : ∫ t in Set.Ioc (Real.sqrt x) x, 1 / (Real.log t) ^ 2 ≤
        ∫ _t in Set.Ioc (Real.sqrt x) x, (4 / (Real.log x) ^ 2) := by
      apply setIntegral_mono_on hInt2 (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      intro t ht
      have hlogsq : Real.log (Real.sqrt x) = Real.log x / 2 := by
        have h := Real.log_pow (Real.sqrt x) 2
        rw [Real.sq_sqrt hx0.le] at h
        push_cast at h
        linarith
      have hlogt : Real.log x / 2 ≤ Real.log t := by
        rw [← hlogsq]
        exact Real.log_le_log (by linarith) (le_of_lt ht.1)
      have hsq : (Real.log x) ^ 2 / 4 ≤ (Real.log t) ^ 2 := by nlinarith
      have hlogt_pos : 0 < Real.log t := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hval : ∫ _t in Set.Ioc (Real.sqrt x) x, (4 / (Real.log x) ^ 2) =
        (x - Real.sqrt x) * (4 / (Real.log x) ^ 2) := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have hsub : (x - Real.sqrt x) * (4 / (Real.log x) ^ 2) ≤ 4 * x / (Real.log x) ^ 2 := by
      have hpos : 0 ≤ 4 / (Real.log x) ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_right (show x - Real.sqrt x ≤ x by linarith) hpos
      have h2 : x * (4 / (Real.log x) ^ 2) = 4 * x / (Real.log x) ^ 2 := by ring
      linarith
    linarith
  have hB1' : 9 * Real.sqrt x ≤ 144 * x / (Real.log x) ^ 2 := by
    have hlsq := log_sq_le_sixteen_sqrt (by linarith : 1 ≤ x)
    rw [le_div_iff₀ (by positivity)]
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    nlinarith [Real.sqrt_nonneg x]
  have hsum : 144 * x / (Real.log x) ^ 2 + 4 * x / (Real.log x) ^ 2 ≤ 300 * x / (Real.log x) ^ 2 := by
    have hrew : 300 * x / (Real.log x) ^ 2 - (144 * x / (Real.log x) ^ 2 + 4 * x / (Real.log x) ^ 2) =
        152 * (x / (Real.log x) ^ 2) := by ring
    have hpos : 0 ≤ x / (Real.log x) ^ 2 := by positivity
    linarith
  linarith

private lemma integral_theta_div_le {x : ℝ} (hx : 4 ≤ x) :
    ∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      600 * x / (Real.log x) ^ 2 := by
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  have hCont1 : ContinuousOn (fun t : ℝ => 2 * (1 / (Real.log t) ^ 2)) (Set.Icc (3 / 2 : ℝ) x) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 2
    · intro t ht
      have hlp : 0 < Real.log t :=
        lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
          (Real.log_le_log (by norm_num) ht.1)
      exact pow_ne_zero 2 hlp.ne'
  have hDom : IntegrableOn (fun t : ℝ => 2 * (1 / (Real.log t) ^ 2)) (Set.Ioc (3 / 2 : ℝ) x) volume :=
    hCont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hMeas : AEStronglyMeasurable (fun t : ℝ => Chebyshev.theta t / (t * (Real.log t) ^ 2))
      (volume.restrict (Set.Ioc (3 / 2 : ℝ) x)) := by
    have hmt : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    have hml : Measurable (fun t : ℝ => t * (Real.log t) ^ 2) :=
      measurable_id.mul (Real.measurable_log.pow_const 2)
    exact (hmt.div hml).aestronglyMeasurable
  have hIntL : IntegrableOn (fun t : ℝ => Chebyshev.theta t / (t * (Real.log t) ^ 2))
      (Set.Ioc (3 / 2 : ℝ) x) volume := by
    refine Integrable.mono' hDom hMeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlp : 0 < Real.log t :=
      lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
        (Real.log_le_log (by norm_num) (le_of_lt ht.1))
    have hth0 := Chebyshev.theta_nonneg t
    have hth1 := Chebyshev.theta_le_log4_mul_x ht0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hth0 (by positivity))]
    rw [show (2 : ℝ) * (1 / (Real.log t) ^ 2) = (2 * t) / (t * (Real.log t) ^ 2) by
      field_simp [ht0.ne', hlp.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hle : ∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) ≤
      2 * ∫ t in Set.Ioc (3 / 2 : ℝ) x, 1 / (Real.log t) ^ 2 := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hIntL hDom measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlp : 0 < Real.log t :=
      lt_of_lt_of_le (by linarith [log_three_halves_ge_one_third])
        (Real.log_le_log (by norm_num) (le_of_lt ht.1))
    have hth1 := Chebyshev.theta_le_log4_mul_x ht0.le
    rw [show (2 : ℝ) * (1 / (Real.log t) ^ 2) = (2 * t) / (t * (Real.log t) ^ 2) by
      field_simp [ht0.ne', hlp.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hB := integral_inv_log_sq_bound hx
  have hrew : 2 * (300 * x / (Real.log x) ^ 2) = 600 * x / (Real.log x) ^ 2 := by ring
  linarith

lemma primeCount_le_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (primeCount x : ℝ) ≤ 1000 * x / Real.log x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogx : (1 / 2 : ℝ) < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hlogx0 : 0 < Real.log x := by linarith
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  by_cases h4 : 4 ≤ x
  · rw [primeCount_eq_theta_abel hx]
    have hth : Chebyshev.theta x / Real.log x ≤ 2 * x / Real.log x := by
      have h1 := Chebyshev.theta_le_log4_mul_x (by linarith : 0 ≤ x)
      have h2 : Chebyshev.theta x ≤ 2 * x := by nlinarith
      exact div_le_div_of_nonneg_right h2 hlogx0.le
    have hInt := integral_theta_div_le h4
    have hB' : 600 * x / (Real.log x) ^ 2 ≤ 998 * x / Real.log x := by
      have h1 : (1 : ℝ) ≤ Real.log 4 := by
        have h4eq : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [h4eq, Real.log_pow]; push_cast; linarith
      have hlx1 : 1 ≤ Real.log x := le_trans h1 (Real.log_le_log (by norm_num) h4)
      have hlx_sq : Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
      have hdiv : x / (Real.log x) ^ 2 ≤ x / Real.log x :=
        div_le_div_of_nonneg_left (by linarith) hlogx0 hlx_sq
      have hA : 600 * x / (Real.log x) ^ 2 = 600 * (x / (Real.log x) ^ 2) := by ring
      have hB : 998 * x / Real.log x = 998 * (x / Real.log x) := by ring
      rw [hA, hB]
      have hpos : 0 ≤ x / Real.log x := by positivity
      linarith
    have hsum : 2 * x / Real.log x + 998 * x / Real.log x = 1000 * x / Real.log x := by ring
    linarith
  · have hx_lt : x < 4 := lt_of_not_ge h4
    have hcard : (primeCount x : ℝ) ≤ x := by
      unfold primeCount
      have hsub : ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime).card ≤ (Finset.Icc (1 : ℕ) ⌊x⌋₊).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hsub
      have hle : (⌊x⌋₊ + 1 - 1 : ℕ) = ⌊x⌋₊ := by omega
      rw [hle] at hsub
      exact le_trans (by exact_mod_cast hsub) (Nat.floor_le (by linarith))
    have hlog_le : Real.log x ≤ 2 := le_trans (Real.log_le_log (by linarith) hx_lt.le) hlog4
    have h1 : x ≤ 1000 * x / Real.log x := by
      rw [le_div_iff₀ hlogx0]; nlinarith
    linarith

lemma pi_asymp_of_RH
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(primeCount x : ℝ) - x / Real.log x| ≤ C * x / (Real.log x) ^ 2 := by
  obtain ⟨Cθ, hCθpos, hθ⟩ := theta_asymp_of_RH hRH
  refine ⟨216 * Cθ + 700, by linarith, fun x hx => ?_⟩
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogx : (1 / 2 : ℝ) < Real.log x := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hx)
  have hlogx0 : 0 < Real.log x := by linarith
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  by_cases h4 : 4 ≤ x
  · rw [primeCount_eq_theta_abel hx]
    have hsplit : Chebyshev.theta x / Real.log x +
        (∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) - x / Real.log x =
        (Chebyshev.theta x - x) / Real.log x +
        ∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by ring
    rw [hsplit]
    have htri := abs_add_le ((Chebyshev.theta x - x) / Real.log x)
      (∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2))
    have hT1 : |(Chebyshev.theta x - x) / Real.log x| ≤ 216 * Cθ * x / (Real.log x) ^ 2 := by
      rw [abs_div, abs_of_pos hlogx0, div_le_div_iff₀ hlogx0 (by positivity)]
      have h1 := hθ x hx
      have h3 := log_cube_le_sqrt (by linarith : 1 ≤ x)
      have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
      have hmul : |Chebyshev.theta x - x| * (Real.log x) ^ 2 ≤
          Cθ * Real.sqrt x * (Real.log x) ^ 3 * Real.log x := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (Real.log x) ^ 2)
        linarith
      have hstep : Cθ * Real.sqrt x * (Real.log x) ^ 3 * Real.log x ≤
          Cθ * Real.sqrt x * (216 * Real.sqrt x) * Real.log x := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Cθ * Real.sqrt x)
        have := mul_le_mul_of_nonneg_right this hlogx0.le
        linarith
      have heq : Cθ * Real.sqrt x * (216 * Real.sqrt x) * Real.log x =
          216 * Cθ * x * Real.log x := by
        calc Cθ * Real.sqrt x * (216 * Real.sqrt x) * Real.log x
            = 216 * Cθ * (Real.sqrt x * Real.sqrt x) * Real.log x := by ring
          _ = 216 * Cθ * x * Real.log x := by rw [hsqx]
      linarith
    have hT2_nonneg : 0 ≤ ∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2) := by
      apply setIntegral_nonneg measurableSet_Ioc
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      exact div_nonneg (Chebyshev.theta_nonneg t) (by positivity)
    have hT2 : |∫ t in Set.Ioc (3 / 2 : ℝ) x, Chebyshev.theta t / (t * (Real.log t) ^ 2)| ≤
        600 * x / (Real.log x) ^ 2 := by
      rw [abs_of_nonneg hT2_nonneg]
      exact integral_theta_div_le h4
    have hrhs : 216 * Cθ * x / (Real.log x) ^ 2 + 600 * x / (Real.log x) ^ 2 ≤
        (216 * Cθ + 700) * x / (Real.log x) ^ 2 := by
      have hpos : 0 ≤ x / (Real.log x) ^ 2 := by positivity
      have hrew : (216 * Cθ + 700) * x / (Real.log x) ^ 2 -
          (216 * Cθ * x / (Real.log x) ^ 2 + 600 * x / (Real.log x) ^ 2) =
          100 * (x / (Real.log x) ^ 2) := by ring
      linarith
    linarith
  · have hx_lt : x < 4 := lt_of_not_ge h4
    have hcard : (primeCount x : ℝ) ≤ 4 := by
      unfold primeCount
      have hsub : ((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime).card ≤ (Finset.Icc (1 : ℕ) ⌊x⌋₊).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hsub
      have hle : (⌊x⌋₊ + 1 - 1 : ℕ) = ⌊x⌋₊ := by omega
      rw [hle] at hsub
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have hc : (((Finset.Icc (1 : ℕ) ⌊x⌋₊).filter Nat.Prime).card : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        exact_mod_cast hsub
      linarith
    have hdiv_le : x / Real.log x ≤ 8 := by
      rw [div_le_iff₀ hlogx0]; linarith
    have habs : |(primeCount x : ℝ) - x / Real.log x| ≤ 8 := by
      rw [abs_le]
      have h0 : (0 : ℝ) ≤ (primeCount x : ℝ) := Nat.cast_nonneg _
      have h0' : (0 : ℝ) ≤ x / Real.log x := by positivity
      constructor <;> linarith
    have hlog_le : Real.log x ≤ 2 := le_trans (Real.log_le_log (by linarith) hx_lt.le) hlog4
    have hsq_le : (Real.log x) ^ 2 ≤ 4 := by nlinarith
    have hbot : (1 / 2 : ℝ) ≤ x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hbig : 8 ≤ (216 * Cθ + 700) * x / (Real.log x) ^ 2 := by
      have hrew : (216 * Cθ + 700) * x / (Real.log x) ^ 2 =
          (216 * Cθ + 700) * (x / (Real.log x) ^ 2) := by ring
      rw [hrew]
      nlinarith
    linarith

/-! ### Prime Reciprocal Tail Sums -/

lemma sum_inv_prime_sq_tail {z w : ℝ} (hz : 2 ≤ z) :
    (∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 / z := by
  have hzfl_ge2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hsub : (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime ⊆ Finset.Icc (⌊z⌋₊ + 1) ⌊w⌋₊ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    omega
  have hle1 : (∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) ≤
      ∑ n ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊w⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hle2 : ∑ n ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊w⌋₊, (1 : ℝ) / ((n : ℝ) ^ 2) ≤
      ∑ n ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊w⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by
      have h1 := (Finset.mem_Icc.mp hn).1
      have : 2 ≤ n := by omega
      exact_mod_cast this
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hrew : (1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      field_simp [hn0.ne', hn1.ne']; ring
    rw [hrew, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htele : ∑ n ∈ Finset.Icc (⌊z⌋₊ + 1) ⌊w⌋₊, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) ≤
      1 / (⌊z⌋₊ : ℝ) := by
    by_cases hle : ⌊z⌋₊ + 1 ≤ ⌊w⌋₊
    · have hsum : ∀ m : ℕ, ⌊z⌋₊ ≤ m →
          ∑ n ∈ Finset.Icc (⌊z⌋₊ + 1) m, ((1 : ℝ) / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            1 / (⌊z⌋₊ : ℝ) - 1 / (m : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le hm with heq | hlt
          · rw [← heq, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
          · have hle_m : ⌊z⌋₊ ≤ m := by omega
            have hIcc : Finset.Icc (⌊z⌋₊ + 1) (m + 1) =
                insert (m + 1) (Finset.Icc (⌊z⌋₊ + 1) m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih hle_m]
            push_cast
            ring
      rw [hsum ⌊w⌋₊ (by omega)]
      have hpos : (0 : ℝ) ≤ 1 / (⌊w⌋₊ : ℝ) := by positivity
      linarith
    · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
      positivity
  have hfl : (1 : ℝ) / (⌊z⌋₊ : ℝ) ≤ 2 / z := by
    have hfl_pos : (0 : ℝ) < (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊z⌋₊)
    have hlt : z < (⌊z⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z
    have hge1 : (1 : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊z⌋₊)
    rw [div_le_div_iff₀ hfl_pos (by linarith)]
    linarith
  linarith

lemma sum_inv_prime_log_sq_tail {z w : ℝ} (hz : 2 ≤ z) (hzw : z ≤ w) :
    (∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
      (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) ≤ 20 / (Real.log z) ^ 2 := by
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log (k : ℝ) else 0
  let f : ℝ → ℝ := fun t => 1 / (t * (Real.log t) ^ 3)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := log_two_gt_half
  have hlogz : (1 / 2 : ℝ) < Real.log z := lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) hz)
  have hlogz0 : 0 < Real.log z := by linarith
  have hlog4 : Real.log 4 ≤ 2 := log_four_le_two
  have hderiv : ∀ t ∈ Set.Icc z w,
      HasDerivAt f (-(Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4)) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
    have hdenom : HasDerivAt (fun x : ℝ => x * (Real.log x) ^ 3)
        ((Real.log t) ^ 3 + 3 * (Real.log t) ^ 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 3) (3 * (Real.log t) ^ 2 * t⁻¹) t :=
        (Real.hasDerivAt_log ht0.ne').pow 3
      have h2 := (hasDerivAt_id' t).mul h1
      convert h2 using 1
      field_simp [ht0.ne']
    have hinv := hdenom.inv (by positivity : t * (Real.log t) ^ 3 ≠ 0)
    convert hinv using 1
    · ext x; simp only [f, one_div, Pi.inv_apply]
    · field_simp [ht0.ne', hlogt.ne']
  have hdiff : ∀ t ∈ Set.Icc z w, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hContDeriv : ContinuousOn (fun t : ℝ => -(Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4))
      (Set.Icc z w) := by
    apply ContinuousOn.div
    · exact ((Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).add
        continuousOn_const).neg
    · exact (continuousOn_id.pow 2).mul
        ((Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 4)
    · intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
      exact mul_ne_zero (pow_ne_zero 2 ht0.ne') (pow_ne_zero 4 hlogt.ne')
  have hIntDeriv : IntegrableOn (deriv f) (Set.Icc z w) volume := by
    refine (hContDeriv.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact ((hderiv t ht).deriv).symm
  have habel := sum_mul_eq_sub_sub_integral_mul c (by linarith : (0 : ℝ) ≤ z) hzw hdiff hIntDeriv
  have hLHS : ∑ k ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, f (k : ℝ) * c k =
      ∑ p ∈ (Finset.Ioc ⌊z⌋₊ ⌊w⌋₊).filter Nat.Prime,
        (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hp : k.Prime
    · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
      have hlogk : Real.log (k : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
      simp only [f, c, hp, ↓reduceIte]
      field_simp [hlogk]
    · simp only [c, hp, ↓reduceIte, mul_zero]
  rw [hLHS, theta_sum_Icc_zero w, theta_sum_Icc_zero z] at habel
  have hfw : f w * Chebyshev.theta w ≤ 4 / (Real.log z) ^ 2 := by
    have hw0 : 0 < w := by linarith
    have hlogw : Real.log z ≤ Real.log w := Real.log_le_log (by linarith) hzw
    have hlogw0 : 0 < Real.log w := lt_of_lt_of_le hlogz0 hlogw
    have hth := Chebyshev.theta_le_log4_mul_x hw0.le
    dsimp only [f]
    have h1 : 1 / (w * (Real.log w) ^ 3) * Chebyshev.theta w ≤ 2 / (Real.log w) ^ 3 := by
      have hth2 : Chebyshev.theta w ≤ 2 * w := by nlinarith
      rw [show (2 : ℝ) / (Real.log w) ^ 3 = 1 / (w * (Real.log w) ^ 3) * (2 * w) by
        field_simp [hw0.ne', hlogw0.ne']]
      exact mul_le_mul_of_nonneg_left hth2 (by positivity)
    have h2 : 2 / (Real.log w) ^ 3 ≤ 4 / (Real.log z) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : (Real.log z) ^ 2 ≤ (Real.log w) ^ 2 := by nlinarith
      have hcube : (Real.log w) ^ 2 ≤ 2 * (Real.log w) ^ 3 := by nlinarith
      linarith
    linarith
  have hfz : 0 ≤ f z * Chebyshev.theta z := by
    dsimp only [f]
    exact mul_nonneg (by positivity) (Chebyshev.theta_nonneg z)
  have hInt : -(∫ t in Set.Ioc z w, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤
      14 / (Real.log z) ^ 2 := by
    rw [← integral_neg]
    have hDomCont : ContinuousOn (fun t : ℝ => 14 / (t * (Real.log t) ^ 3)) (Set.Icc z w) := by
      apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.mul
          ((Real.continuousOn_log.mono (fun t ht => by change t ≠ 0; linarith [ht.1])).pow 3)
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
        exact mul_ne_zero ht0.ne' (pow_ne_zero 3 hlogt.ne')
    have hDom : IntegrableOn (fun t : ℝ => 14 / (t * (Real.log t) ^ 3)) (Set.Ioc z w) volume :=
      hDomCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hMeas : AEStronglyMeasurable
        (fun t : ℝ => -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k))
        (volume.restrict (Set.Ioc z w)) := by
      have h1 : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Ioc z w)) :=
        (hIntDeriv.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t : ℝ => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
          (volume.restrict (Set.Ioc z w)) := by
        have hEq : (fun t : ℝ => ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta := by
          ext t; exact theta_sum_Icc_zero t
        rw [hEq]
        exact Chebyshev.theta_mono.measurable.aestronglyMeasurable
      exact (h1.mul h2).neg
    have hpt_le : ∀ t ∈ Set.Ioc z w,
        0 ≤ -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ∧
        -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤ 14 / (t * (Real.log t) ^ 3) := by
      intro t ht
      have htIcc : t ∈ Set.Icc z w := ⟨le_of_lt ht.1, ht.2⟩
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : (1 / 2 : ℝ) < Real.log t :=
        lt_of_lt_of_le hlogz (Real.log_le_log (by linarith) (le_of_lt ht.1))
      have hlogt0 : 0 < Real.log t := by linarith
      rw [(hderiv t htIcc).deriv, theta_sum_Icc_zero t]
      have hth0 := Chebyshev.theta_nonneg t
      have hth1 := Chebyshev.theta_le_log4_mul_x ht0.le
      have hrew : -(-(Real.log t + 3) / (t ^ 2 * (Real.log t) ^ 4) * Chebyshev.theta t) =
          (Real.log t + 3) * Chebyshev.theta t / (t ^ 2 * (Real.log t) ^ 4) := by ring
      rw [hrew]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlt3 : Real.log t + 3 ≤ 7 * Real.log t := by linarith
      have hth2 : Chebyshev.theta t ≤ 2 * t := by nlinarith
      have hprod : (Real.log t + 3) * Chebyshev.theta t ≤ 14 * t * Real.log t := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ t * (Real.log t) ^ 3)
      linarith
    have hIntL : IntegrableOn (fun t : ℝ => -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k))
        (Set.Ioc z w) volume := by
      refine Integrable.mono' hDom hMeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt_le t ht).1]
      exact (hpt_le t ht).2
    have hle_int : ∫ t in Set.Ioc z w, -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤
        ∫ t in Set.Ioc z w, 14 / (t * (Real.log t) ^ 3) :=
      setIntegral_mono_on hIntL hDom measurableSet_Ioc (fun t ht => (hpt_le t ht).2)
    have heval : ∫ t in Set.Ioc z w, 14 / (t * (Real.log t) ^ 3) =
        7 / (Real.log z) ^ 2 - 7 / (Real.log w) ^ 2 := by
      rw [← intervalIntegral.integral_of_le hzw]
      have hd : ∀ t ∈ Set.uIcc z w,
          HasDerivAt (fun y : ℝ => -7 / (Real.log y) ^ 2) (14 / (t * (Real.log t) ^ 3)) t := by
        intro t ht
        rw [Set.uIcc_of_le hzw] at ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hlogt : 0 < Real.log t := lt_of_lt_of_le hlogz0 (Real.log_le_log (by linarith) ht.1)
        have hsq : HasDerivAt (fun y : ℝ => (Real.log y) ^ 2) (2 * Real.log t * t⁻¹) t := by
          have h := (Real.hasDerivAt_log ht0.ne').pow 2
          convert h using 1
          ring
        have hinv := (hsq.inv (by positivity)).const_mul (-7 : ℝ)
        convert hinv using 1
        · ext y; simp only [Pi.inv_apply]; ring
        · field_simp [ht0.ne', hlogt.ne']; ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hDomCont.intervalIntegrable_of_Icc (μ := volume) hzw)
      rw [hftc]; ring
    have hposw : 0 ≤ 7 / (Real.log w) ^ 2 := by positivity
    have hposz : 0 ≤ 7 / (Real.log z) ^ 2 := by positivity
    have h714 : 7 / (Real.log z) ^ 2 ≤ 14 / (Real.log z) ^ 2 := by
      have hrew : 14 / (Real.log z) ^ 2 - 7 / (Real.log z) ^ 2 = 7 / (Real.log z) ^ 2 := by ring
      linarith
    linarith
  have hsum20 : 4 / (Real.log z) ^ 2 + 14 / (Real.log z) ^ 2 ≤ 20 / (Real.log z) ^ 2 := by
    have hrew : 20 / (Real.log z) ^ 2 - (4 / (Real.log z) ^ 2 + 14 / (Real.log z) ^ 2) =
        2 / (Real.log z) ^ 2 := by ring
    have hpos : 0 ≤ 2 / (Real.log z) ^ 2 := by positivity
    linarith
  linarith

end Conjectures.Goldbach.Maier1985.PrimeBounds
