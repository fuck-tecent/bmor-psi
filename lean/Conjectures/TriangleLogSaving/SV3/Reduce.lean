import Conjectures.TriangleLogSaving.SV3.Elem
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet

open Real Filter Finset Set MeasureTheory ArithmeticFunction
open scoped Topology Classical

namespace Conjectures.TriangleLogSaving.SV3Aux

noncomputable section

/-! ### Möbius identity for squarefree indicator and `∑' μ(r)/r² = 6/π²` -/

lemma svSq_eq_sum_moebius {k M : ℕ} (hk : 1 ≤ k) (hkM : k ≤ M) :
    svSq k = ∑ r ∈ Finset.Icc 1 M, if r ^ 2 ∣ k then (ArithmeticFunction.moebius r : ℝ) else 0 := by
  let m : ℕ := ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)
  have hm_pos : 0 < m := Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have hr_iff : ∀ r : ℕ, 1 ≤ r → (r ^ 2 ∣ k ↔ r ∣ m) := by
    intro r hr
    have hr0 : r ≠ 0 := by omega
    have hk0 : k ≠ 0 := by omega
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hfac_m : ∀ p : ℕ, m.factorization p = k.factorization p / 2 := by
      intro p
      dsimp only [m]
      have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ) (x : ℕ), (∑ q ∈ s, f q) x = ∑ q ∈ s, f q x := by
        intro s f x; induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [Nat.factorization_prod fun q hq => (pow_pos (Nat.mem_primeFactors.mp hq).1.pos _).ne', hsum_apply]
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp : p ∈ k.primeFactors
      · rw [Finset.sum_eq_single p]
        · rw [Nat.Prime.factorization_self (Nat.mem_primeFactors.mp hp).1, mul_one]
        · intro q hq hqp
          rw [(Nat.mem_primeFactors.mp hq).1.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
        · intro h; exact (h hp).elim
      · rw [Finset.sum_eq_zero]
        · have h0 : k.factorization p = 0 := by
            by_contra hne
            exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne),
              Nat.dvd_of_factorization_pos hne, hk0⟩)
          rw [h0]; simp
        · intro q hq
          have hqp : q ≠ p := fun h => hp (h ▸ hq)
          rw [(Nat.mem_primeFactors.mp hq).1.factorization, Finsupp.single_eq_of_ne hqp.symm, mul_zero]
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr0) hk0,
      ← Nat.factorization_le_iff_dvd hr0 hm0]
    simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hfac_m]
    constructor
    · intro h p; have := h p; omega
    · intro h p; have := h p; omega
  have hm_le_M : m ≤ M := by
    have hm2 : m ^ 2 ∣ k := (hr_iff m hm_pos).mpr dvd_rfl
    have hle : m ^ 2 ≤ k := Nat.le_of_dvd (by omega) hm2
    have hm_le : m ≤ m ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m
    omega
  have hdiv_sub : m.divisors ⊆ Finset.Icc 1 M := by
    intro r hr
    have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) hm_pos
    have hr2 : r ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hr)
    exact Finset.mem_Icc.mpr ⟨hr1, hr2.trans hm_le_M⟩
  have hsum_eq : (∑ r ∈ Finset.Icc 1 M, if r ^ 2 ∣ k then (ArithmeticFunction.moebius r : ℝ) else 0) =
      ∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hr1, _⟩, hdvd⟩
      exact ⟨(hr_iff r hr1).mp hdvd, hm_pos.ne'⟩
    · rintro ⟨hdvd, _⟩
      have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hdvd hm_pos
      have hr2 : r ≤ m := Nat.le_of_dvd hm_pos hdvd
      exact ⟨⟨hr1, hr2.trans hm_le_M⟩, (hr_iff r hr1).mpr hdvd⟩
  rw [hsum_eq]
  have hmob : (∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℤ)) = if m = 1 then 1 else 0 := by
    have h1 : (∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℤ)) =
        (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m := by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (f := fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hm_pos).ne'
      have hne : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨hd_ne, Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hd)⟩
      simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
    rw [h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hmobR : (∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℝ)) = if m = 1 then 1 else 0 := by
    have : ((∑ r ∈ m.divisors, (ArithmeticFunction.moebius r : ℤ) : ℤ) : ℝ) =
        ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast hmob
    push_cast at this
    simpa using this
  rw [hmobR]
  unfold svSq
  have hsqf_iff : Squarefree k ↔ m = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one (by omega)]
    constructor
    · intro h
      dsimp only [m]
      refine Finset.prod_eq_one fun p hp => ?_
      have h1 := h p
      have : k.factorization p / 2 = 0 := by omega
      rw [this, pow_zero]
    · intro hm1 p
      by_cases hp : p ∈ k.primeFactors
      · have hle : p ^ (k.factorization p / 2) ∣ m :=
          Finset.dvd_prod_of_mem _ hp
        rw [hm1] at hle
        have hpeq : p ^ (k.factorization p / 2) = 1 := Nat.eq_one_of_dvd_one hle
        have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
        have hdiv0 : k.factorization p / 2 = 0 := by
          by_contra hne
          have : 2 ≤ p ^ (k.factorization p / 2) :=
            le_trans hp2 (Nat.le_self_pow hne p)
          omega
        omega
      · have h0 : k.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne),
            Nat.dvd_of_factorization_pos hne, by omega⟩)
        omega
  by_cases h : Squarefree k
  · have hm1 := hsqf_iff.mp h
    simp only [h, hm1, ↓reduceIte]
  · have hm0 : ¬ m = 1 := fun hm1 => h (hsqf_iff.mpr hm1)
    simp only [h, hm0, ↓reduceIte]

lemma tsum_moebius_div_sq :
    (∑' r : ℕ, (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  have hmul : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 * riemannZeta 2 = 1 := by
    have h1 := LSeries_one_mul_Lseries_moebius (s := (2 : ℂ)) (by norm_num)
    rw [LSeries_one_eq_riemannZeta (by norm_num), mul_comm] at h1
    simpa [ArithmeticFunction.intCoe_apply] using h1
  have hz2 : riemannZeta (2 : ℂ) = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two
  have hL2 : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    rw [hz2] at hmul
    have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi2] at hmul ⊢
    linear_combination hmul
  have hterm : ∀ n : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 n =
      (((ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro n
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, Complex.cpow_ofNat, Complex.ofReal_div,
        Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsum_real : Summable (fun r : ℕ => (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
    have hm1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := r)
      exact_mod_cast this
    exact div_le_div_of_nonneg_right hm1 (sq_nonneg _)
  have hcast : (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) 2).re =
      ∑' r : ℕ, (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 := by
    unfold LSeries
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [← hcast, hL2]
  have : (6 / (Real.pi : ℂ) ^ 2) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

/-! ### Regime 1 (`1 ≤ h ≤ Y^(1/6)`): Unconditional `O(√h)` bound via `SF2` -/

lemma sv_small_h_variance :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ {Y h : ℝ}, 1 ≤ Y → 1 ≤ h → h ≤ Y ^ (1 / 6 : ℝ) →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ C_sm * Real.sqrt h := by
  obtain ⟨C_sf, hCsf, Hsf⟩ := Conjectures.TriangleLogSaving.SF2
  refine ⟨max 1000 (6 * C_sf + 1000), by positivity, ?_⟩
  intro Y h hY1 hh1 hh_le
  have hY0 : 0 < Y := by linarith
  have hh_le_Y : h ≤ Y := by
    calc h ≤ Y ^ (1 / 6 : ℝ) := hh_le
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  have hdelta_meas : Measurable (fun u : ℝ => svDelta u h ^ 2) := by
    have hQ_mono : Monotone svQ := by
      intro a b hab
      unfold svQ
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
        fun _ _ _ => by unfold svSq; split_ifs <;> norm_num
    exact (((hQ_mono.measurable.comp (measurable_id.add_const h)).sub hQ_mono.measurable).sub_const _).pow_const 2
  have hdelta_int : IntegrableOn (fun u : ℝ => svDelta u h ^ 2) (Set.Icc Y (2 * Y)) := by
    let B : ℝ := (h + 2) ^ 2
    refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hdelta_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hQ_diff_nn : 0 ≤ svQ (u + h) - svQ u := by
      unfold svQ
      have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono (show u ≤ u + h by linarith))
      linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq) fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
    have hQ_diff_ub : svQ (u + h) - svQ u ≤ h + 1 := by
      unfold svQ
      have h1 : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
      have hdiff_set : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
      have hsum_sub : (∑ k ∈ Finset.Icc 1 ⌊u + h⌋₊, svSq k) - ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, svSq k =
          ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k := by
        rw [← hdiff_set, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right h1)]
      rw [hsum_sub]
      calc (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k)
          ≤ ∑ _k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
        _ = ((⌊u + h⌋₊ - ⌊u⌋₊ : ℕ) : ℝ) := by simp
        _ = (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by rw [Nat.cast_sub h1]
        _ ≤ (u + h) - (u - 1) := by linarith [Nat.floor_le (by linarith [hu.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
        _ = h + 1 := by ring
    have hmean_ub : (6 / Real.pi ^ 2) * h ≤ h := by
      have hpi := Real.pi_gt_three
      have : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
      nlinarith
    have habs : |svDelta u h| ≤ h + 2 := by
      unfold svDelta; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
    change ‖svDelta u h ^ 2‖ ≤ B
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  by_cases hY16 : Y < 16
  · have hh2 : h < 2 := by
      have h1 : Y ^ (1 / 6 : ℝ) < (16 : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_lt_rpow hY0.le hY16 (by norm_num)
      have h2 : (16 : ℝ) ^ (1 / 6 : ℝ) < 2 := by
        have hpow : ((16 : ℝ) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) < (2 : ℝ) ^ (6 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
          norm_num
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 6
        linarith
      linarith
    have hpt : ∀ u ∈ Set.Icc Y (2 * Y), svDelta u h ^ 2 ≤ 16 := by
      intro u hu
      have hQ_diff_nn : 0 ≤ svQ (u + h) - svQ u := by
        unfold svQ
        have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊u + h⌋₊ :=
        Finset.Icc_subset_Icc_right (Nat.floor_mono (show u ≤ u + h by linarith))
        linarith [Finset.sum_le_sum_of_subset_of_nonneg hsub (f := svSq) fun _ _ _ => by unfold svSq; split_ifs <;> norm_num]
      have hQ_diff_ub : svQ (u + h) - svQ u ≤ h + 1 := by
        unfold svQ
        have h1 : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
        have hdiff_set : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        have hsum_sub : (∑ k ∈ Finset.Icc 1 ⌊u + h⌋₊, svSq k) - ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, svSq k =
            ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k := by
          rw [← hdiff_set, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right h1)]
        rw [hsum_sub]
        calc (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k)
            ≤ ∑ _k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by unfold svSq; split_ifs <;> norm_num
          _ = (⌊u + h⌋₊ : ℝ) - (⌊u⌋₊ : ℝ) := by simp [Nat.cast_sub h1]
          _ ≤ h + 1 := by linarith [Nat.floor_le (by linarith [hu.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
      have hmean_ub : (6 / Real.pi ^ 2) * h ≤ h := by
        have hpi := Real.pi_gt_three
        have : 6 / Real.pi ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
        nlinarith
      have habs : |svDelta u h| ≤ 4 := by
        unfold svDelta; rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (6 / Real.pi ^ 2) * h by positivity]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq; norm_num at hsq; exact hsq
    have hint : (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) ≤ 16 * Y := by
      calc _ ≤ ∫ _u in Set.Icc Y (2 * Y), (16 : ℝ) :=
            MeasureTheory.setIntegral_mono_on hdelta_int (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
        _ = 16 * Y := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith : Y ≤ 2 * Y)]; ring
    have hsqrt1 : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
    calc (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ (16 * Y) / Y :=
          div_le_div_of_nonneg_right hint hY0.le
      _ = 16 := by field_simp [hY0.ne']
      _ ≤ max 1000 (6 * C_sf + 1000) * Real.sqrt h := by
          have : (1000 : ℝ) ≤ max 1000 (6 * C_sf + 1000) := le_max_left _ _
          nlinarith
  · have hY_ge16 : 16 ≤ Y := not_lt.mp hY16
    let R : ℝ := Real.sqrt Y
    have hR_ge4 : 4 ≤ R := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hY_ge16
    let D : ℕ := ⌊Real.sqrt R⌋₊
    have hsqrtR_eq : Real.sqrt R = Y ^ (1 / 4 : ℝ) := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]
      norm_num
    have hD_ge2 : 2 ≤ D := by
      dsimp only [D]
      have : (2 : ℝ) ≤ Real.sqrt R := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hR_ge4
      exact Nat.le_floor this
    have hD_ge_half : Y ^ (1 / 4 : ℝ) / 2 ≤ (D : ℝ) := by
      have h1 : Real.sqrt R - 1 < (D : ℝ) := by linarith [Nat.lt_floor_add_one (Real.sqrt R)]
      have h2 : (2 : ℝ) ≤ Real.sqrt R := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt hR_ge4
      rw [← hsqrtR_eq]
      linarith
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    let M : ℕ := ⌊3 * Y⌋₊
    let SR : ℝ → ℝ := fun u =>
      ∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) *
        ((⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ) - h / (r : ℝ) ^ 2)
    let ak : ℕ → ℝ := fun k =>
      ∑ r ∈ Finset.Ioc D M, if r ^ 2 ∣ k then (ArithmeticFunction.moebius r : ℝ) else 0
    let Ttail : ℝ → ℝ := fun u => ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, ak k
    let ctail : ℝ := h * ∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0
    -- Pointwise decomposition: svDelta u h = SR u + Ttail u - ctail for u ∈ [Y, 2*Y]
    have hdecomp : ∀ u ∈ Set.Icc Y (2 * Y), svDelta u h = SR u + Ttail u - ctail := by
      intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      have huh0 : 0 ≤ u + h := by linarith [hu.1]
      have hfl_le : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
      have hfl_M : ⌊u + h⌋₊ ≤ M := Nat.floor_mono (by linarith [hu.2])
      have hQdiff : svQ (u + h) - svQ u = ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k := by
        unfold svQ
        have hd : Finset.Icc 1 ⌊u + h⌋₊ \ Finset.Icc 1 ⌊u⌋₊ = Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊ := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [← hd, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hfl_le)]
      have hsum_k : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, svSq k) =
          (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) *
            ((⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ))) + Ttail u := by
        have hD_le_M : D ≤ M := by
          have : Real.sqrt R ≤ 3 * Y := by
            rw [hsqrtR_eq]
            calc Y ^ (1 / 4 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
              _ = Y := Real.rpow_one Y
              _ ≤ 3 * Y := by linarith
          exact Nat.floor_mono this
        have hsplit_k : ∀ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊,
            svSq k = (∑ r ∈ Finset.Icc 1 D, if r ^ 2 ∣ k then (ArithmeticFunction.moebius r : ℝ) else 0) + ak k := by
          intro k hk
          have hk1 : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
          have hkM : k ≤ M := (Finset.mem_Ioc.mp hk).2.trans hfl_M
          rw [svSq_eq_sum_moebius hk1 hkM]
          have hun : Finset.Icc 1 M = Finset.Icc 1 D ∪ Finset.Ioc D M := by
            ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
          have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D M) := by
            rw [Finset.disjoint_left]; intro r h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          rw [hun, Finset.sum_union hdisj]
        rw [Finset.sum_congr rfl hsplit_k, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr2_pos : 0 < r ^ 2 := pow_pos (by omega) 2
        have hcnt_r : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, if r ^ 2 ∣ k then (ArithmeticFunction.moebius r : ℝ) else 0) =
            (ArithmeticFunction.moebius r : ℝ) * ((⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcard_eq : ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun k => r ^ 2 ∣ k)).card =
              ⌊u + h⌋₊ / r ^ 2 - ⌊u⌋₊ / r ^ 2 := by
            have hbij : ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).filter (fun k => r ^ 2 ∣ k)) =
                (Finset.Ioc (⌊u⌋₊ / r ^ 2) (⌊u + h⌋₊ / r ^ 2)).image (fun m => m * r ^ 2) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
              constructor
              · rintro ⟨⟨h1, h2⟩, ⟨m, rfl⟩⟩
                refine ⟨m, ⟨?_, ?_⟩, by ring⟩
                · by_contra hle; push Not at hle
                  have := Nat.mul_le_mul_right (r ^ 2) hle
                  have := Nat.div_mul_le_self ⌊u⌋₊ (r ^ 2)
                  linarith
                · rw [Nat.le_div_iff_mul_le hr2_pos]; linarith
              · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
                refine ⟨⟨?_, ?_⟩, ⟨m, by ring⟩⟩
                · have := Nat.lt_div_mul_add (a := ⌊u⌋₊) (b := r ^ 2) hr2_pos
                  have : (⌊u⌋₊ / r ^ 2 + 1) * r ^ 2 ≤ m * r ^ 2 := Nat.mul_le_mul_right _ (by omega)
                  linarith
                · exact (Nat.le_div_iff_mul_le hr2_pos).mp h2
            rw [hbij, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hr2_pos h)]
            simp
          rw [hcard_eq, Nat.cast_sub (Nat.div_le_div_right hfl_le)]
          have hfl_div : ∀ y : ℝ, 0 ≤ y → ((⌊y⌋₊ / r ^ 2 : ℕ) : ℝ) = (⌊y / (r : ℝ) ^ 2⌋ : ℝ) := by
            intro y hy
            have h1 : (⌊y / (r : ℝ) ^ 2⌋ : ℤ) = (⌊y / (r : ℝ) ^ 2⌋₊ : ℤ) :=
              Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le (by positivity : (0 : ℝ) ≤ y / (r : ℝ) ^ 2),
                by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (y / (r : ℝ) ^ 2)⟩
            have h2 : ⌊y / (r : ℝ) ^ 2⌋₊ = ⌊y⌋₊ / r ^ 2 := by
              rw [Nat.floor_eq_iff (by positivity)]
              constructor
              · rw [le_div_iff₀ (by positivity)]
                have h3 : ((⌊y⌋₊ / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 ≤ (⌊y⌋₊ : ℝ) := by
                  exact_mod_cast Nat.div_mul_le_self ⌊y⌋₊ (r ^ 2)
                exact h3.trans (Nat.floor_le hy)
              · rw [div_lt_iff₀ (by positivity)]
                have h3 : (⌊y⌋₊ : ℝ) + 1 ≤ (((⌊y⌋₊ / r ^ 2 : ℕ) + 1 : ℕ) : ℝ) * (r : ℝ) ^ 2 := by
                  have := Nat.lt_div_mul_add (a := ⌊y⌋₊) (b := r ^ 2) hr2_pos
                  have : ⌊y⌋₊ + 1 ≤ (⌊y⌋₊ / r ^ 2 + 1) * r ^ 2 := by linarith
                  exact_mod_cast this
                have h4 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
                push_cast at h3 ⊢
                linarith
            rw [h1, h2, Int.cast_natCast]
          rw [hfl_div (u + h) huh0, hfl_div u hu0]
        exact hcnt_r
      have htsum_split : (6 / Real.pi ^ 2) * h =
          (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) * (h / (r : ℝ) ^ 2)) + ctail := by
        have hsum_all : Summable (fun r : ℕ => (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) := by
          refine Summable.of_norm ?_
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
            (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
          rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
          have hm1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
          exact div_le_div_of_nonneg_right hm1 (sq_nonneg _)
        have htsum_eq : (∑' r : ℕ, (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) =
            (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) +
            ∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0 := by
          have h1 := (hsum_all.sum_add_tsum_compl (s := Finset.range (D + 1))).symm
          have hrng : (∑ r ∈ Finset.range (D + 1), (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2) =
              ∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 := by
            have hsub : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
              ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsub, Finset.sum_insert (by simp)]
            simp
          have hcompl : (∑' x : ↥(Finset.range (D + 1) : Set ℕ)ᶜ,
                (ArithmeticFunction.moebius (x : ℕ) : ℝ) / ((x : ℕ) : ℝ) ^ 2) =
              ∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0 := by
            rw [tsum_subtype ((Finset.range (D + 1) : Set ℕ)ᶜ)
              (fun r : ℕ => (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2)]
            refine tsum_congr fun r => ?_
            simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
            by_cases hlt : D < r
            · have hnr : ¬ r < D + 1 := by omega
              simp only [hnr, hlt, not_false_eq_true, ↓reduceIte]
            · have hnr : r < D + 1 := by omega
              simp only [hnr, hlt, not_true_eq_false, ↓reduceIte]
          rw [h1, hrng, hcompl]
        rw [← tsum_moebius_div_sq, htsum_eq, add_mul, mul_comm _ h]
        dsimp only [ctail]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
        · ring
      unfold svDelta SR
      rw [hQdiff, hsum_k, htsum_split]
      have hSR : (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) *
            ((⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ) - h / (r : ℝ) ^ 2)) =
          (∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) *
            ((⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ))) -
          ∑ r ∈ Finset.Icc 1 D, (ArithmeticFunction.moebius r : ℝ) * (h / (r : ℝ) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith
    -- Bound each of the 3 pieces in L^2 on [Y, 2*Y]
    have hctail_bd : |ctail| ≤ 4 := by
      dsimp only [ctail]
      rw [abs_mul, abs_of_pos (by linarith : 0 < h)]
      have htsum_le : |∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0| ≤
          2 / (D : ℝ) := by
        have hsum_abs : Summable (fun r : ℕ => if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0) :=
          Summable.of_nonneg_of_le (fun r => by split_ifs <;> positivity)
            (fun r => by split_ifs; exact le_rfl; positivity)
            (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
        have hnorm_le : ∀ r : ℕ,
            ‖if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0‖ ≤
              if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0 := by
          intro r
          split_ifs
          · rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (r : ℝ))]
            have hm1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
            exact div_le_div_of_nonneg_right hm1 (sq_nonneg _)
          · simp
        have hsum_norm : Summable (fun r : ℕ =>
            ‖if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hsum_abs
        have h1 : ‖∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0‖ ≤
            ∑' r : ℕ, ‖if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0‖ :=
          norm_tsum_le_tsum_norm hsum_norm
        have h2 : (∑' r : ℕ, ‖if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0‖) ≤
            ∑' r : ℕ, if D < r then (1 : ℝ) / (r : ℝ) ^ 2 else 0 :=
          hsum_norm.tsum_le_tsum hnorm_le hsum_abs
        have h3 := sum_inv_sq_tail_le D
        have hDne : D ≠ 0 := by omega
        simp only [hDne, ↓reduceIte] at h3
        exact h1.trans (h2.trans h3)
      have hh_Y14 : h ≤ Y ^ (1 / 4 : ℝ) :=
        hh_le.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
      calc h * |∑' r : ℕ, if D < r then (ArithmeticFunction.moebius r : ℝ) / (r : ℝ) ^ 2 else 0|
          ≤ h * (2 / (D : ℝ)) := mul_le_mul_of_nonneg_left htsum_le (by linarith)
        _ ≤ Y ^ (1 / 4 : ℝ) * (2 / (Y ^ (1 / 4 : ℝ) / 2)) := by
            apply mul_le_mul hh_Y14 _ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_ge_half
        _ = 4 := by
            have hne : Y ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY0 _).ne'
            field_simp [hne]; ring
    have hctail_sq : ctail ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hctail_bd 2
      rw [sq_abs] at this; norm_num at this; exact this
    -- Piece 1: SF2 bound on SR
    have hSR_int_bd : (∫ u in Set.Icc Y (2 * Y), SR u ^ 2) ≤ 2 * C_sf * Y * Real.sqrt h := by
      have hsf := (Hsf R R h Y Y (by linarith) le_rfl hh1 hY0.le).1
      have h2Y : Y + Y = 2 * Y := by ring
      have hR2 : R ^ 2 = Y := Real.sq_sqrt hY0.le
      rw [h2Y, hR2] at hsf
      refine hsf.trans_eq (by ring)
    -- Piece 2: Tail integral via Cauchy-Schwarz + sum_sq_tail_divisors_le
    have hTtail_pt : ∀ u ∈ Set.Icc Y (2 * Y),
        Ttail u ^ 2 ≤ (2 * h) * ∑ k ∈ Finset.Icc 1 M,
          if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0 := by
      intro u hu
      have hfl_le : ⌊u⌋₊ ≤ ⌊u + h⌋₊ := Nat.floor_mono (by linarith)
      have hfl_M : ⌊u + h⌋₊ ≤ M := Nat.floor_mono (by linarith [hu.2])
      have hcs : Ttail u ^ 2 ≤ ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).card : ℝ) * ∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, ak k ^ 2 := by
        simpa [Ttail] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊) (fun _ => (1 : ℝ)) ak
      have hcard : ((Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊).card : ℝ) ≤ 2 * h := by
        simp only [Nat.card_Ioc, Nat.cast_sub hfl_le]
        linarith [Nat.floor_le (by linarith [hu.1] : 0 ≤ u + h), Nat.lt_floor_add_one u]
      have hsum_eq : (∑ k ∈ Finset.Ioc ⌊u⌋₊ ⌊u + h⌋₊, ak k ^ 2) =
          ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k
        simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨h1, h2⟩
          have hk1 : 1 ≤ k := by omega
          have hk_gt : u < (k : ℝ) := by
            have : (⌊u⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊u⌋₊ + 1 ≤ k by omega)
            linarith [Nat.lt_floor_add_one u]
          have hk_le : (k : ℝ) ≤ u + h :=
            (Nat.cast_le.mpr h2).trans (Nat.floor_le (by linarith [hu.1]))
          exact ⟨⟨hk1, h2.trans hfl_M⟩, hk_gt, hk_le⟩
        · rintro ⟨_, h1, h2⟩
          exact ⟨Nat.floor_lt (by linarith [hu.1]) |>.mpr h1, Nat.le_floor h2⟩
      rw [← hsum_eq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hTtail_int_bd : (∫ u in Set.Icc Y (2 * Y),
        (2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) ≤
        288 * Y * Real.sqrt h := by
      have hind_int : ∀ k ∈ Finset.Icc 1 M, IntegrableOn
          (fun u : ℝ => if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0)
          (Set.Icc Y (2 * Y)) := by
        intro k _
        have hset : {u : ℝ | u < (k : ℝ) ∧ (k : ℝ) ≤ u + h} = Set.Ico ((k : ℝ) - h) (k : ℝ) := by
          ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]; constructor <;> intro h' <;> constructor <;> linarith
        have heq : (fun u : ℝ => if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) =
            (Set.Ico ((k : ℝ) - h) (k : ℝ)).indicator (fun _ => ak k ^ 2) := by
          funext u; simp only [Set.indicator, Set.mem_Ico]
          by_cases hc : u < (k : ℝ) ∧ (k : ℝ) ≤ u + h
          · have h' : (k : ℝ) - h ≤ u ∧ u < (k : ℝ) := ⟨by linarith, hc.1⟩
            simp only [hc, h']
          · have h' : ¬ ((k : ℝ) - h ≤ u ∧ u < (k : ℝ)) := fun h'' => hc ⟨h''.2, by linarith⟩
            simp only [hc, h', ↓reduceIte]
        rw [heq]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
      have hind_le : ∀ k ∈ Finset.Icc 1 M,
          (∫ u in Set.Icc Y (2 * Y), if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) ≤
          h * ak k ^ 2 := by
        intro k _
        have heq : (fun u : ℝ => if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) =
            (Set.Ico ((k : ℝ) - h) (k : ℝ)).indicator (fun _ => ak k ^ 2) := by
          funext u; simp only [Set.indicator, Set.mem_Ico]
          by_cases hc : u < (k : ℝ) ∧ (k : ℝ) ≤ u + h
          · have h' : (k : ℝ) - h ≤ u ∧ u < (k : ℝ) := ⟨by linarith, hc.1⟩
            simp only [hc, h']
          · have h' : ¬ ((k : ℝ) - h ≤ u ∧ u < (k : ℝ)) := fun h'' => hc ⟨h''.2, by linarith⟩
            simp only [hc, h', ↓reduceIte]
        rw [heq, MeasureTheory.setIntegral_indicator measurableSet_Ico,
          MeasureTheory.setIntegral_const, smul_eq_mul]
        have hvol : volume.real (Set.Icc Y (2 * Y) ∩ Set.Ico ((k : ℝ) - h) (k : ℝ)) ≤ h := by
          have h1 : volume.real (Set.Icc Y (2 * Y) ∩ Set.Ico ((k : ℝ) - h) (k : ℝ)) ≤
              volume.real (Set.Ico ((k : ℝ) - h) (k : ℝ)) :=
            MeasureTheory.measureReal_mono Set.inter_subset_right measure_Ico_lt_top.ne
          rw [Real.volume_real_Ico_of_le (by linarith : (k : ℝ) - h ≤ (k : ℝ))] at h1
          linarith
        exact mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
      rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum (Finset.Icc 1 M) hind_int]
      have hsum_ak : (∑ k ∈ Finset.Icc 1 M, ak k ^ 2) ≤ 24 * (M : ℝ) / (D : ℝ) := by
        have hle : ∀ k ∈ Finset.Icc 1 M, ak k ^ 2 ≤
            (∑ r ∈ Finset.Ioc D M, if r ^ 2 ∣ k then (1 : ℝ) else 0) ^ 2 := by
          intro k _
          have habs : |ak k| ≤ ∑ r ∈ Finset.Ioc D M, if r ^ 2 ∣ k then (1 : ℝ) else 0 := by
            dsimp only [ak]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
            split_ifs
            · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
            · simp
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
        exact (Finset.sum_le_sum hle).trans (sum_sq_tail_divisors_le (by omega))
      have hM_le : (M : ℝ) ≤ 3 * Y := Nat.floor_le (by positivity)
      have hh32 : h ^ 2 / Y ^ (1 / 4 : ℝ) ≤ Real.sqrt h := by
        have h1 : h ^ (3 / 2 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
          calc h ^ (3 / 2 : ℝ) ≤ (Y ^ (1 / 6 : ℝ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (by linarith) hh_le (by norm_num)
            _ = Y ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul hY0.le]; norm_num
        rw [div_le_iff₀ (Real.rpow_pos_of_pos hY0 _)]
        have h2 : Real.sqrt h * h ^ (3 / 2 : ℝ) = h ^ 2 := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith : 0 < h)]
          norm_num
        calc h ^ 2 = Real.sqrt h * h ^ (3 / 2 : ℝ) := h2.symm
          _ ≤ Real.sqrt h * Y ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      calc (2 * h) * (∑ k ∈ Finset.Icc 1 M, ∫ u in Set.Icc Y (2 * Y),
              if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0)
          ≤ (2 * h) * (∑ k ∈ Finset.Icc 1 M, h * ak k ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hind_le) (by positivity)
        _ = (2 * h ^ 2) * ∑ k ∈ Finset.Icc 1 M, ak k ^ 2 := by rw [← Finset.mul_sum]; ring
        _ ≤ (2 * h ^ 2) * (24 * (M : ℝ) / (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ak (by positivity)
        _ ≤ (2 * h ^ 2) * (24 * (3 * Y) / (Y ^ (1 / 4 : ℝ) / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div₀ (by positivity) (by linarith) (by positivity) hD_ge_half
        _ = 288 * Y * (h ^ 2 / Y ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 288 * Y * Real.sqrt h := mul_le_mul_of_nonneg_left hh32 (by positivity)
    -- Combine the 3 pieces using (a + b - c)^2 <= 3*(a^2 + b^2 + c^2)
    have hSR_int : IntegrableOn (fun u => SR u ^ 2) (Set.Icc Y (2 * Y)) := by
      have hm : Measurable (fun u => SR u ^ 2) := by
        unfold SR
        refine (Finset.measurable_sum _ fun r _ => ?_).pow_const 2
        refine measurable_const.mul ((((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp
            (Int.measurable_floor.comp ((measurable_id.add_const h).div_const _))).sub
          ((measurable_from_top (f := ((↑) : ℤ → ℝ))).comp
            (Int.measurable_floor.comp (measurable_id.div_const _)))).sub_const _)
      -- SR is uniformly bounded on [Y, 2*Y]
      let B : ℝ := ((D : ℝ) * (h + 3)) ^ 2
      refine (integrableOn_const (C := B) (hs := measure_Icc_lt_top.ne)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
      have habs : |SR u| ≤ (D : ℝ) * (h + 3) := by
        dsimp only [SR]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _r ∈ Finset.Icc 1 D, (h + 3) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
                nlinarith
              rw [abs_mul]
              have hm1 : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
              have hfl : |(⌊(u + h) / (r : ℝ) ^ 2⌋ : ℝ) - (⌊u / (r : ℝ) ^ 2⌋ : ℝ) - h / (r : ℝ) ^ 2| ≤ h + 3 := by
                have h1 := Int.floor_le ((u + h) / (r : ℝ) ^ 2)
                have h2 := Int.lt_floor_add_one ((u + h) / (r : ℝ) ^ 2)
                have h3 := Int.floor_le (u / (r : ℝ) ^ 2)
                have h4 := Int.lt_floor_add_one (u / (r : ℝ) ^ 2)
                have hdiv : (u + h) / (r : ℝ) ^ 2 - u / (r : ℝ) ^ 2 = h / (r : ℝ) ^ 2 := by ring
                rw [abs_le]; constructor <;> linarith
              calc |(ArithmeticFunction.moebius r : ℝ)| * _ ≤ 1 * (h + 3) :=
                    mul_le_mul hm1 hfl (abs_nonneg _) zero_le_one
                _ = h + 3 := one_mul _
          _ = (D : ℝ) * (h + 3) := by simp; ring
      change ‖SR u ^ 2‖ ≤ B
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hT_rhs_int : IntegrableOn
        (fun u => (2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0)
        (Set.Icc Y (2 * Y)) := by
      have hind : ∀ k ∈ Finset.Icc 1 M, IntegrableOn
          (fun u : ℝ => if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0)
          (Set.Icc Y (2 * Y)) := by
        intro k _
        have heq : (fun u : ℝ => if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) =
            (Set.Ico ((k : ℝ) - h) (k : ℝ)).indicator (fun _ => ak k ^ 2) := by
          funext u; simp only [Set.indicator, Set.mem_Ico]
          by_cases hc : u < (k : ℝ) ∧ (k : ℝ) ≤ u + h
          · have h' : (k : ℝ) - h ≤ u ∧ u < (k : ℝ) := ⟨by linarith, hc.1⟩
            simp only [hc, h']
          · have h' : ¬ ((k : ℝ) - h ≤ u ∧ u < (k : ℝ)) := fun h'' => hc ⟨h''.2, by linarith⟩
            simp only [hc, h', ↓reduceIte]
        rw [heq]
        exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ico
      have hsum_int : IntegrableOn
          (fun u => ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0)
          (Set.Icc Y (2 * Y)) :=
        MeasureTheory.integrable_finsetSum (Finset.Icc 1 M) hind
      exact hsum_int.const_mul (2 * h)
    have hpt_all : ∀ u ∈ Set.Icc Y (2 * Y),
        svDelta u h ^ 2 ≤ 3 * SR u ^ 2 +
          3 * ((2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) +
          48 := by
      intro u hu
      rw [hdecomp u hu]
      have h3 : (SR u + Ttail u - ctail) ^ 2 ≤ 3 * (SR u ^ 2 + Ttail u ^ 2 + ctail ^ 2) := by
        nlinarith [sq_nonneg (SR u - Ttail u), sq_nonneg (SR u + ctail), sq_nonneg (Ttail u + ctail)]
      have hT := hTtail_pt u hu
      linarith
    have hint_all : (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) ≤
        (6 * C_sf + 1000) * Y * Real.sqrt h := by
      have hsqrt1 : 1 ≤ Real.sqrt h := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
      have hi_48 : IntegrableOn (fun _u : ℝ => (48 : ℝ)) (Set.Icc Y (2 * Y)) :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      have hi_1 : IntegrableOn (fun u : ℝ => 3 * SR u ^ 2) (Set.Icc Y (2 * Y)) := hSR_int.const_mul 3
      have hi_2 : IntegrableOn
          (fun u : ℝ => 3 * ((2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0))
          (Set.Icc Y (2 * Y)) := hT_rhs_int.const_mul 3
      have hi_12 : IntegrableOn
          (fun u : ℝ => 3 * SR u ^ 2 +
            3 * ((2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0))
          (Set.Icc Y (2 * Y)) := hi_1.add hi_2
      have hi_123 : IntegrableOn
          (fun u : ℝ => 3 * SR u ^ 2 +
            3 * ((2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) + 48)
          (Set.Icc Y (2 * Y)) := hi_12.add hi_48
      calc (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2)
          ≤ ∫ u in Set.Icc Y (2 * Y), (3 * SR u ^ 2 +
              3 * ((2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) +
              48) :=
            MeasureTheory.setIntegral_mono_on hdelta_int hi_123 measurableSet_Icc hpt_all
        _ = 3 * (∫ u in Set.Icc Y (2 * Y), SR u ^ 2) +
            3 * (∫ u in Set.Icc Y (2 * Y), (2 * h) * ∑ k ∈ Finset.Icc 1 M, if u < (k : ℝ) ∧ (k : ℝ) ≤ u + h then ak k ^ 2 else 0) +
            48 * Y := by
            rw [MeasureTheory.integral_add hi_12 hi_48, MeasureTheory.integral_add hi_1 hi_2,
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
              MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith : Y ≤ 2 * Y)]
            ring
        _ ≤ 3 * (2 * C_sf * Y * Real.sqrt h) + 3 * (288 * Y * Real.sqrt h) + 48 * Y := by
            linarith [hSR_int_bd, hTtail_int_bd]
        _ ≤ (6 * C_sf + 1000) * Y * Real.sqrt h := by nlinarith
    calc (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y
        ≤ ((6 * C_sf + 1000) * Y * Real.sqrt h) / Y := div_le_div_of_nonneg_right hint_all hY0.le
      _ = (6 * C_sf + 1000) * Real.sqrt h := by field_simp [hY0.ne']
      _ ≤ max 1000 (6 * C_sf + 1000) * Real.sqrt h := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

/-! ### Minkowski reduction from `svDelta` L2 bound to `svVar` -/

lemma l2_finset_triangle {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    Real.sqrt (∑ x ∈ s, (f x + g x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, f x ^ 2) + Real.sqrt (∑ x ∈ s, g x ^ 2) := by
  have hf : 0 ≤ ∑ x ∈ s, f x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg : 0 ≤ ∑ x ∈ s, g x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s f g
  have hcross : (∑ x ∈ s, f x * g x) ≤ Real.sqrt (∑ x ∈ s, f x ^ 2) * Real.sqrt (∑ x ∈ s, g x ^ 2) := by
    rw [← Real.sqrt_mul hf]
    exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs)
  have hsq : (∑ x ∈ s, (f x + g x) ^ 2) ≤
      (Real.sqrt (∑ x ∈ s, f x ^ 2) + Real.sqrt (∑ x ∈ s, g x ^ 2)) ^ 2 := by
    have hexp : (∑ x ∈ s, (f x + g x) ^ 2) =
        (∑ x ∈ s, f x ^ 2) + 2 * (∑ x ∈ s, f x * g x) + ∑ x ∈ s, g x ^ 2 := by
      have h2 : (∑ x ∈ s, 2 * f x * g x) = 2 * ∑ x ∈ s, f x * g x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      simp_rw [add_sq, Finset.sum_add_distrib, h2]
    rw [hexp, add_sq, Real.sq_sqrt hf, Real.sq_sqrt hg]
    linarith
  calc Real.sqrt (∑ x ∈ s, (f x + g x) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ x ∈ s, f x ^ 2) + Real.sqrt (∑ x ∈ s, g x ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ x ∈ s, f x ^ 2) + Real.sqrt (∑ x ∈ s, g x ^ 2) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

lemma l2_finset_sum_le {ι κ : Type*} (s : Finset ι) (t : Finset κ) (F : κ → ι → ℝ) :
    Real.sqrt (∑ x ∈ s, (∑ d ∈ t, F d x) ^ 2) ≤
      ∑ d ∈ t, Real.sqrt (∑ x ∈ s, F d x ^ 2) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (l2_finset_triangle s (F a) (fun x => ∑ d ∈ u, F d x)).trans (add_le_add le_rfl ih)

lemma sv_minkowski_reduction {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hDelta : ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤ K * h ^ ((1 / 2 : ℝ) + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X H : ℕ, 0 < a → 2 ≤ X → 1 ≤ H → H ≤ X →
      svVar a X H ≤ C * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2 := by
  obtain ⟨C₄, hC₄, HC₄⟩ := svC_summable_bound (s := 1 / 4) (by norm_num)
  let B : ℝ := max (Real.sqrt K) (Real.sqrt 6)
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.sqrt_pos.mpr hK) (le_max_left _ _)
  refine ⟨(B * C₄) ^ 2, by positivity, ?_⟩
  intro a X H ha hX hH hHX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hH_ge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  -- For every N ≥ 2*X + H and x ∈ Ico X (2*X):
  -- (∑_{q ∈ Ioc x (x+H)} svV a q) - H * svM a = (∑_{d ∈ Icc 1 N} svC a d * svDelta (x/d) (H/d)) - H * (6/π^2) * (∑'_{d > N} svC a d / d)
  have hexp_N : ∀ (N : ℕ), 2 * X + H ≤ N → ∀ x ∈ Finset.Ico X (2 * X),
      (∑ q ∈ Finset.Ioc x (x + H), svV a q) - (H : ℝ) * svM a =
        (∑ d ∈ Finset.Icc 1 N, svC a d * svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ))) -
        (H : ℝ) * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0) := by
    intro N hN x hx
    have hxIco := Finset.mem_Ico.mp hx
    have hsum_v : (∑ q ∈ Finset.Ioc x (x + H), svV a q) =
        ∑ d ∈ Finset.Icc 1 N, svC a d * (svQ (((x : ℝ) + (H : ℝ)) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ))) := by
      have h1 : ∀ q ∈ Finset.Ioc x (x + H),
          svV a q = ∑ d ∈ Finset.Icc 1 N, if d ∣ q then (if Squarefree (q / d) then svC a d else 0) else 0 := by
        intro q hq
        have hq1 : 0 < q := by have := (Finset.mem_Ioc.mp hq).1; omega
        have hqN : q ≤ N := by have := (Finset.mem_Ioc.mp hq).2; omega
        rw [svV_conv ha hq1]
        have hsub : q.divisors ⊆ Finset.Icc 1 N := by
          intro d hd
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hq1,
            (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors hd)).trans hqN⟩
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hdvd := Nat.dvd_of_mem_divisors hd
          simp only [hdvd, ↓reduceIte]
        · intro d _ hd_not
          have hnotdvd : ¬ d ∣ q := fun h => hd_not (Nat.mem_divisors.mpr ⟨h, hq1.ne'⟩)
          simp [hnotdvd]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hfl_x : ⌊(x : ℝ) / (d : ℝ)⌋₊ = x / d := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self x d
        · rw [div_lt_iff₀ hd_pos]
          have := Nat.lt_div_mul_add (a := x) (b := d) (by omega)
          exact_mod_cast (show x < (x / d + 1) * d by linarith)
      have hfl_xH : ⌊((x : ℝ) + (H : ℝ)) / (d : ℝ)⌋₊ = (x + H) / d := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self (x + H) d
        · rw [div_lt_iff₀ hd_pos]
          have := Nat.lt_div_mul_add (a := x + H) (b := d) (by omega)
          exact_mod_cast (show x + H < ((x + H) / d + 1) * d by linarith)
      have hQdiff : svQ (((x : ℝ) + (H : ℝ)) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ)) =
          ∑ k ∈ Finset.Ioc (x / d) ((x + H) / d), svSq k := by
        unfold svQ
        rw [hfl_x, hfl_xH]
        have hle : x / d ≤ (x + H) / d := Nat.div_le_div_right (by omega)
        have hdset : Finset.Icc 1 ((x + H) / d) \ Finset.Icc 1 (x / d) = Finset.Ioc (x / d) ((x + H) / d) := by
          ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
        rw [← hdset, Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hle)]
      rw [hQdiff, Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij' (fun q _ => q / d) (fun k _ => k * d) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter, Finset.mem_Ioc] at hq
        rw [Finset.mem_Ioc]
        obtain ⟨k, rfl⟩ := hq.2
        have hqk : d * k / d = k := Nat.mul_div_cancel_left k (by omega)
        rw [hqk]
        constructor
        · by_contra hle; push Not at hle
          have := Nat.mul_le_mul_right d hle
          have := Nat.div_mul_le_self x d
          nlinarith [hq.1.1]
        · exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith [hq.1.2])
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_filter, Finset.mem_Ioc]
        have hgt : x < k * d := by
          have := Nat.lt_div_mul_add (a := x) (b := d) (by omega)
          have : (x / d + 1) * d ≤ k * d := Nat.mul_le_mul_right d (by omega)
          linarith
        have hle : k * d ≤ x + H := (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hk.2
        exact ⟨⟨hgt, hle⟩, dvd_mul_left d k⟩
      · intro q hq
        rw [Finset.mem_filter] at hq
        exact Nat.div_mul_cancel hq.2
      · intro k _
        exact Nat.mul_div_cancel k (by omega)
      · intro q _
        unfold svSq
        split_ifs <;> ring
    have hM_split : (H : ℝ) * svM a =
        (∑ d ∈ Finset.Icc 1 N, svC a d * ((6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ)))) +
        (H : ℝ) * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0) := by
      unfold svM
      have hsum_c := svC_div_summable ha
      have htsum_eq : (∑' d : ℕ, svC a d / (d : ℝ)) =
          (∑ d ∈ Finset.Icc 1 N, svC a d / (d : ℝ)) +
          ∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0 := by
        have h1 := (hsum_c.sum_add_tsum_compl (s := Finset.range (N + 1))).symm
        have hrng : (∑ d ∈ Finset.range (N + 1), svC a d / (d : ℝ)) =
            ∑ d ∈ Finset.Icc 1 N, svC a d / (d : ℝ) := by
          have hsub : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsub, Finset.sum_insert (by simp)]
          simp [svC]
        have hcompl : (∑' d : ↥(Finset.range (N + 1) : Set ℕ)ᶜ, svC a (d : ℕ) / ((d : ℕ) : ℝ)) =
            ∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0 := by
          rw [tsum_subtype ((Finset.range (N + 1) : Set ℕ)ᶜ) (fun r : ℕ => svC a r / (r : ℝ))]
          refine tsum_congr fun r => ?_
          simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
          by_cases hlt : N < r
          · have hnr : ¬ r < N + 1 := by omega
            simp only [hnr, hlt, not_false_eq_true, ↓reduceIte]
          · have hnr : r < N + 1 := by omega
            simp only [hnr, hlt, not_true_eq_false, ↓reduceIte]
        rw [h1, hrng, hcompl]
      rw [htsum_eq]
      have hdist : (H : ℝ) * (6 / Real.pi ^ 2 * ((∑ d ∈ Finset.Icc 1 N, svC a d / (d : ℝ)) +
          ∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0)) =
          (∑ d ∈ Finset.Icc 1 N, svC a d * ((6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ)))) +
          (H : ℝ) * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0) := by
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun d _ => by ring
        · ring
      exact hdist
    rw [hsum_v, hM_split]
    have hsub : (∑ d ∈ Finset.Icc 1 N, svC a d * (svQ (((x : ℝ) + (H : ℝ)) / (d : ℝ)) - svQ ((x : ℝ) / (d : ℝ)))) -
        (∑ d ∈ Finset.Icc 1 N, svC a d * ((6 / Real.pi ^ 2) * ((H : ℝ) / (d : ℝ)))) =
        ∑ d ∈ Finset.Icc 1 N, svC a d * svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold svDelta
      rw [show ((x : ℝ) + (H : ℝ)) / (d : ℝ) = (x : ℝ) / (d : ℝ) + (H : ℝ) / (d : ℝ) by ring]
      ring
    linarith
  -- Uniform bound on each d-slice L2 norm
  have hd_bd : ∀ d : ℕ, 1 ≤ d →
      Real.sqrt ((∑ x ∈ Finset.Ico X (2 * X), svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2) / (X : ℝ)) ≤
        B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d hd1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    by_cases hdH : d ≤ H
    · rw [sv_discrete_eq_continuous (by omega) hd1]
      have hh1 : (1 : ℝ) ≤ (H : ℝ) / (d : ℝ) := (one_le_div hd_pos).mpr (by exact_mod_cast hdH)
      have hhY : (H : ℝ) / (d : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hHX) hd_pos.le
      have h1 := hDelta hh1 hhY
      have h2 : Real.sqrt (K * ((H : ℝ) / (d : ℝ)) ^ ((1 / 2 : ℝ) + δ)) =
          Real.sqrt K * ((H : ℝ) / (d : ℝ)) ^ ((1 / 4 : ℝ) + δ / 2) := by
        rw [Real.sqrt_mul hK.le]
        congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have h3 : ((H : ℝ) / (d : ℝ)) ^ ((1 / 4 : ℝ) + δ / 2) ≤
          (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.div_rpow hH_pos.le hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1 (by linarith)
      calc Real.sqrt _ ≤ Real.sqrt (K * ((H : ℝ) / (d : ℝ)) ^ ((1 / 2 : ℝ) + δ)) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt K * ((H : ℝ) / (d : ℝ)) ^ ((1 / 4 : ℝ) + δ / 2) := h2
        _ ≤ B * ((H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (le_max_left _ _) h3 (by positivity) hB_pos.le
        _ = _ := by ring
    · have hlt : H < d := not_le.mp hdH
      have h1 := sv_large_d_bound (by omega) hH hHX hlt
      have hHd_le1 : (H : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hlt.le)
      have h2 : Real.sqrt (6 * ((H : ℝ) / (d : ℝ))) = Real.sqrt 6 * ((H : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        congr 1
        exact Real.sqrt_eq_rpow _
      have h3 : ((H : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) ≤ ((H : ℝ) / (d : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hHd_le1 (by norm_num)
      have h4 : ((H : ℝ) / (d : ℝ)) ^ (1 / 4 : ℝ) ≤
          (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [Real.div_rpow hH_pos.le hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg hd_pos.le]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hH_ge1 (by linarith)
      calc Real.sqrt _ ≤ Real.sqrt (6 * ((H : ℝ) / (d : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 6 * ((H : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) := h2
        _ ≤ B * ((H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
            mul_le_mul (le_max_right _ _) (h3.trans h4) (by positivity) hB_pos.le
        _ = _ := by ring
  -- Take N → ∞ to get Real.sqrt (svVar a X H) ≤ B * C₄ * H^(1/4 + δ/2) * svP (1/4) a
  have hsqrt_le : Real.sqrt (svVar a X H) ≤
      B * C₄ * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * svP (1 / 4) a := by
    let R_tail : ℕ → ℝ := fun N =>
      (H : ℝ) * (6 / Real.pi ^ 2) * (∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0)
    have hR_tend : Tendsto (fun N : ℕ => |R_tail N|) atTop (𝓝 0) := by
      have hsum_c := svC_div_summable ha
      have htend_part : Tendsto (fun N : ℕ => ∑ d ∈ Finset.range (N + 1), svC a d / (d : ℝ))
          atTop (𝓝 (∑' d : ℕ, svC a d / (d : ℝ))) :=
        (hsum_c.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      have htail_eq : ∀ N : ℕ, (∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0) =
          (∑' d : ℕ, svC a d / (d : ℝ)) - ∑ d ∈ Finset.range (N + 1), svC a d / (d : ℝ) := by
        intro N
        have h1 := (hsum_c.sum_add_tsum_compl (s := Finset.range (N + 1))).symm
        have hcompl : (∑' d : ↥(Finset.range (N + 1) : Set ℕ)ᶜ, svC a (d : ℕ) / ((d : ℕ) : ℝ)) =
            ∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0 := by
          rw [tsum_subtype ((Finset.range (N + 1) : Set ℕ)ᶜ) (fun r : ℕ => svC a r / (r : ℝ))]
          refine tsum_congr fun r => ?_
          simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range]
          by_cases hlt : N < r
          · have hnr : ¬ r < N + 1 := by omega
            simp only [hnr, hlt, not_false_eq_true, ↓reduceIte]
          · have hnr : r < N + 1 := by omega
            simp only [hnr, hlt, not_true_eq_false, ↓reduceIte]
        linarith
      have htend0 : Tendsto (fun N : ℕ => ∑' d : ℕ, if N < d then svC a d / (d : ℝ) else 0) atTop (𝓝 0) := by
        simp_rw [htail_eq]
        have hsub0 : (∑' d : ℕ, svC a d / (d : ℝ)) - (∑' d : ℕ, svC a d / (d : ℝ)) = 0 := sub_self _
        rw [← hsub0]
        exact tendsto_const_nhds.sub htend_part
      have hR0 : Tendsto R_tail atTop (𝓝 0) := by
        dsimp only [R_tail]
        simpa using htend0.const_mul ((H : ℝ) * (6 / Real.pi ^ 2))
      simpa using hR0.abs
    have hbound_N : ∀ N : ℕ, 2 * X + H ≤ N →
        Real.sqrt (svVar a X H) ≤
          B * C₄ * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * svP (1 / 4) a + |R_tail N| := by
      intro N hN
      let F : ℕ → ℕ → ℝ := fun d x => svC a d * svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ))
      let Sx : ℕ → ℝ := fun x => ∑ d ∈ Finset.Icc 1 N, F d x
      have hrew : svVar a X H = (∑ x ∈ Finset.Ico X (2 * X), (Sx x + (-R_tail N)) ^ 2) / (X : ℝ) := by
        unfold svVar
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hexp_N N hN x hx]
        dsimp only [Sx, F, R_tail]
        ring
      rw [hrew, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have htri1 := l2_finset_triangle (Finset.Ico X (2 * X)) Sx (fun _ => -R_tail N)
      have htri2 := l2_finset_sum_le (Finset.Ico X (2 * X)) (Finset.Icc 1 N) F
      have hconst_term : Real.sqrt (∑ _x ∈ Finset.Ico X (2 * X), (-R_tail N) ^ 2) / Real.sqrt (X : ℝ) =
          |R_tail N| := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 * X - X = X by omega, nsmul_eq_mul,
          neg_sq, Real.sqrt_mul hX_pos.le, Real.sqrt_sq_eq_abs,
          mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hX_pos).ne']
      have hsum_term : (∑ d ∈ Finset.Icc 1 N,
            Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), F d x ^ 2)) / Real.sqrt (X : ℝ) ≤
          B * C₄ * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * svP (1 / 4) a := by
        rw [Finset.sum_div]
        have hstep : ∀ d ∈ Finset.Icc 1 N,
            Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), F d x ^ 2) / Real.sqrt (X : ℝ) ≤
            (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) * (|svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ))) := by
          intro d hd
          have hfact : (∑ x ∈ Finset.Ico X (2 * X), F d x ^ 2) =
              svC a d ^ 2 * ∑ x ∈ Finset.Ico X (2 * X),
                svDelta ((x : ℝ) / (d : ℝ)) ((H : ℝ) / (d : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by dsimp only [F]; ring
          rw [hfact, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, mul_div_assoc,
            ← Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          have hdb := hd_bd d (Finset.mem_Icc.mp hd).1
          calc |svC a d| * Real.sqrt _ ≤ |svC a d| * (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
                mul_le_mul_of_nonneg_left hdb (abs_nonneg _)
            _ = _ := by ring
        calc (∑ d ∈ Finset.Icc 1 N, Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), F d x ^ 2) / Real.sqrt (X : ℝ))
            ≤ ∑ d ∈ Finset.Icc 1 N, (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) * (|svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ))) :=
              Finset.sum_le_sum hstep
          _ = (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) * ∑ d ∈ Finset.Icc 1 N, |svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) * ∑' d : ℕ, |svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left ((HC₄ a ha).1.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
          _ ≤ (B * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) * (C₄ * svP (1 / 4) a) :=
              mul_le_mul_of_nonneg_left (HC₄ a ha).2 (by positivity)
          _ = B * C₄ * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * svP (1 / 4) a := by ring
      have h1 : Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), (Sx x + (-R_tail N)) ^ 2) / Real.sqrt (X : ℝ) ≤
          Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), Sx x ^ 2) / Real.sqrt (X : ℝ) + |R_tail N| := by
        calc _ ≤ (Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), Sx x ^ 2) +
              Real.sqrt (∑ _x ∈ Finset.Ico X (2 * X), (-R_tail N) ^ 2)) / Real.sqrt (X : ℝ) :=
            div_le_div_of_nonneg_right htri1 (Real.sqrt_nonneg _)
          _ = _ := by rw [add_div, hconst_term]
      have h2 : Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), Sx x ^ 2) / Real.sqrt (X : ℝ) ≤
          (∑ d ∈ Finset.Icc 1 N, Real.sqrt (∑ x ∈ Finset.Ico X (2 * X), F d x ^ 2)) / Real.sqrt (X : ℝ) :=
        div_le_div_of_nonneg_right htri2 (Real.sqrt_nonneg _)
      linarith
    exact le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hR_tend)
      (eventually_atTop.mpr ⟨2 * X + H, hbound_N⟩)
  have hvar_nn : 0 ≤ svVar a X H :=
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  rw [Real.sq_sqrt hvar_nn] at hsq
  have hpow2 : ((H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) ^ 2 = (H : ℝ) ^ ((1 / 2 : ℝ) + δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
    congr 1; ring
  calc svVar a X H
      ≤ (B * C₄ * (H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2) * svP (1 / 4) a) ^ 2 := hsq
    _ = (B * C₄) ^ 2 * (((H : ℝ) ^ ((1 / 4 : ℝ) + δ / 2)) ^ 2) * svP (1 / 4) a ^ 2 := by ring
    _ = (B * C₄) ^ 2 * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2 := by rw [hpow2]

end

end Conjectures.TriangleLogSaving.SV3Aux
