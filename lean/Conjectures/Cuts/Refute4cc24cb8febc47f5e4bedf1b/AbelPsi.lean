import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel
import Conjectures.Cuts.Refute4cc24cb8febc47f5e4bedf1b.Algebra

namespace RefuteMatchingBudget
noncomputable section

open Finset MeasureTheory Set Filter
open scoped Topology

/-! ### Chebyshev psi function and Schoenfeld error wrapper -/

def psiDef (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n

def SchoenfeldPsiHyp : Prop :=
  ∀ x : ℝ, (73.2 : ℝ) ≤ x →
    |psiDef x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)

lemma psiDef_nonneg (x : ℝ) : 0 ≤ psiDef x :=
  Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma psiDef_nat_succ (k : ℕ) :
    psiDef ((k + 1 : ℕ) : ℝ) - psiDef (k : ℝ) = ArithmeticFunction.vonMangoldt (k + 1) := by
  unfold psiDef
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have h1 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : k + 1 ∉ Finset.Icc 1 k := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hnot]
  ring

lemma psiDef_const_on_Ico (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t) (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    psiDef t = psiDef (k : ℝ) := by
  unfold psiDef
  have hf : ⌊t⌋₊ = k := by
    rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)]
    exact ⟨ht1, by simpa using ht2⟩
  rw [hf, Nat.floor_natCast]

lemma psiDef_zero : psiDef 0 = 0 := by
  unfold psiDef
  simp

lemma psiDef_one : psiDef 1 = 0 := by
  unfold psiDef
  simp [ArithmeticFunction.vonMangoldt_apply_one]

lemma psiDef_le_of_le_74 {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 74) :
    |psiDef x - x| ≤ 370 := by
  have hfl : ⌊x⌋₊ ≤ 74 := Nat.floor_le_of_le (by norm_num; linarith)
  have hlog74 : Real.log 74 ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h1 : (27 / 10 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he5]
    have hp : (27 / 10 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hn : (74 : ℝ) < (27 / 10 : ℝ) ^ 5 := by norm_num
    linarith
  have hpsi_le : psiDef x ≤ 370 := by
    unfold psiDef
    calc
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (5 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn74 : (n : ℝ) ≤ 74 := by exact_mod_cast le_trans (Finset.mem_Icc.mp hn).2 hfl
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        exact (ArithmeticFunction.vonMangoldt_le_log).trans
          ((Real.log_le_log hn_pos hn74).trans hlog74)
      _ = ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) * 5 := by simp
      _ ≤ 74 * 5 := by
        have hcard : (Finset.Icc 1 ⌊x⌋₊).card ≤ 74 := by
          rw [Nat.card_Icc]
          omega
        have : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ 74 := by exact_mod_cast hcard
        linarith
      _ = 370 := by norm_num
  have hnn := psiDef_nonneg x
  rw [abs_le]
  constructor <;> linarith

lemma psiDef_sub_bound_Icc (hpsi : SchoenfeldPsiHyp) {R : ℝ} (hR : 74 ≤ R)
    {x : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    |psiDef x - x| ≤ 370 + Real.sqrt R * (Real.log R) ^ 2 / 24 := by
  have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  by_cases h74 : x ≤ 74
  · have h1 := psiDef_le_of_le_74 hx0 h74
    have h2 : 0 ≤ Real.sqrt R * (Real.log R) ^ 2 / 24 := by positivity
    linarith
  · push Not at h74
    have h1 := hpsi x (by linarith)
    have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
    have hsq : Real.sqrt x ≤ Real.sqrt R := Real.sqrt_le_sqrt hxR
    have hlog : Real.log x ≤ Real.log R := Real.log_le_log (by linarith) hxR
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hnum : Real.sqrt x * (Real.log x) ^ 2 ≤ Real.sqrt R * (Real.log R) ^ 2 :=
      mul_le_mul hsq (pow_le_pow_left₀ hlog_nn hlog 2) (sq_nonneg _) (Real.sqrt_nonneg R)
    have hdiv : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt R * (Real.log R) ^ 2 / 24 := by
      calc
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)
            ≤ Real.sqrt R * (Real.log R) ^ 2 / (8 * Real.pi) :=
          div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ Real.sqrt R * (Real.log R) ^ 2 / 24 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    linarith

lemma psiDef_sub_bound_global (hpsi : SchoenfeldPsiHyp) {N : ℝ}
    (hN1 : 4000000000000000000 ≤ N) (hN2 : N ≤ 8000000000000000000)
    {x : ℝ} (hx0 : 0 ≤ x) :
    |psiDef x - x| ≤ 370 + Real.sqrt x * (3872 + 2 * (x / N) ^ 2) / 24 := by
  by_cases h74 : x ≤ 74
  · have h1 := psiDef_le_of_le_74 hx0 h74
    have h2 : 0 ≤ Real.sqrt x * (3872 + 2 * (x / N) ^ 2) / 24 := by positivity
    linarith
  · push Not at h74
    have h1 := hpsi x (by linarith)
    have hpi : (24 : ℝ) < 8 * Real.pi := by linarith [Real.pi_gt_three]
    have hN_pos : 0 < N := by linarith
    have hx_pos : 0 < x := by linarith
    have hlogN : Real.log N ≤ 44 := by
      have hle := Real.log_le_log hN_pos hN2
      have hlt := log_8e18_lt
      linarith
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlogx_le : Real.log x ≤ 44 + x / N := by
      have hmul : x = N * (x / N) := by field_simp [hN_pos.ne']
      have hdiv_pos : 0 < x / N := div_pos hx_pos hN_pos
      have hlog_div : Real.log (x / N) ≤ x / N := by
        have := Real.log_le_sub_one_of_pos hdiv_pos
        linarith
      conv_lhs => rw [hmul]
      rw [Real.log_mul hN_pos.ne' hdiv_pos.ne']
      linarith
    have hlogsq : (Real.log x) ^ 2 ≤ 3872 + 2 * (x / N) ^ 2 := by
      have hsq : (Real.log x) ^ 2 ≤ (44 + x / N) ^ 2 :=
        pow_le_pow_left₀ hlogx_nn hlogx_le 2
      have h2 : (44 + x / N) ^ 2 ≤ 3872 + 2 * (x / N) ^ 2 := by
        nlinarith [sq_nonneg (44 - x / N)]
      linarith
    have hdiv : Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) ≤
        Real.sqrt x * (3872 + 2 * (x / N) ^ 2) / 24 := by
      calc
        Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)
            ≤ Real.sqrt x * (3872 + 2 * (x / N) ^ 2) / (8 * Real.pi) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogsq (Real.sqrt_nonneg x)) (by positivity)
        _ ≤ Real.sqrt x * (3872 + 2 * (x / N) ^ 2) / 24 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    linarith

lemma psiDef_measurable : Measurable psiDef := by
  have hfl : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.measurable_floor
  have hcomp : psiDef = (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) ∘
      (fun t : ℝ => ⌊t⌋₊) := by
    ext t
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp hfl

/-! ### Exact finite and infinite Abel summation for von Mangoldt -/

private lemma abel_disc_complex (K : ℕ) (hK : 1 ≤ K) (f : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc 1 K, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) =
      (psiDef (K : ℝ) : ℂ) * f (K : ℝ) -
        ∑ k ∈ Finset.Icc 1 (K - 1),
          (psiDef (k : ℝ) : ℂ) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [psiDef_one, ArithmeticFunction.vonMangoldt_apply_one]
    · have hm1 : 1 ≤ m := by omega
      have hprev := ih hm1
      have hset1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : m + 1 ∉ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      have hset2 : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by
        simp only [Finset.mem_Icc]
        omega
      have hdiff : (ArithmeticFunction.vonMangoldt (m + 1) : ℂ) =
          (psiDef ((m + 1 : ℕ) : ℝ) : ℂ) - (psiDef (m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, psiDef_nat_succ m]
      rw [hset1, Finset.sum_insert hnot1, hprev, hset2, Finset.sum_insert hnot2, hdiff]
      ring

lemma abel_sum_vonMangoldt_fin_complex {K : ℕ} (hK : 1 ≤ K) {f f' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ), HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc (1 : ℝ) (K : ℝ))) :
    (∑ n ∈ Finset.Icc 1 K, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) -
        (∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t) =
      ((psiDef (K : ℝ) - (K : ℝ) : ℝ) : ℂ) * f (K : ℝ) + f 1 -
        ∫ t : ℝ in (1 : ℝ)..(K : ℝ), ((psiDef t - t : ℝ) : ℂ) * f' t := by
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hint_f : IntervalIntegrable f MeasureTheory.volume 1 (K : ℝ) := by
    have hcont : ContinuousOn f (Set.Icc (1 : ℝ) (K : ℝ)) := fun t ht =>
      (hd t ht).continuousAt.continuousWithinAt
    rw [← Set.uIcc_of_le hK1] at hcont
    exact hcont.intervalIntegrable
  have hint_tf' : IntervalIntegrable (fun t : ℝ => (t : ℂ) * f' t)
      MeasureTheory.volume 1 (K : ℝ) := by
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) * f' t) (Set.Icc (1 : ℝ) (K : ℝ)) :=
      Complex.continuous_ofReal.continuousOn.mul hc
    rw [← Set.uIcc_of_le hK1] at hcont
    exact hcont.intervalIntegrable
  have hibp : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t) =
      (K : ℂ) * f (K : ℝ) - f 1 - ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (t : ℂ) * f' t := by
    have hprod : ∀ t ∈ Set.uIcc (1 : ℝ) (K : ℝ),
        HasDerivAt (fun s : ℝ => (s : ℂ) * f s) (f t + (t : ℂ) * f' t) t := by
      intro t ht
      rw [Set.uIcc_of_le hK1] at ht
      have hid : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := (hasDerivAt_id t).ofReal_comp
      have hm := hid.mul (hd t ht)
      rw [one_mul] at hm
      exact hm
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod (hint_f.add hint_tf')
    rw [intervalIntegral.integral_add hint_f hint_tf'] at hftc
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_natCast] at hftc
    linear_combination hftc
  have hstep : ∀ k : ℕ, 1 ≤ k → k < K →
      IntervalIntegrable (fun t : ℝ => (psiDef t : ℂ) * f' t)
        MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) ∧
      (psiDef (k : ℝ) : ℂ) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ)) =
        ∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), (psiDef t : ℂ) * f' t := by
    intro k hk1 hkK
    have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    have hsub_icc : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) (K : ℝ) := by
      intro t ht
      exact ⟨le_trans (by exact_mod_cast hk1) ht.1, le_trans ht.2 (by exact_mod_cast hkK)⟩
    have hf'i : IntervalIntegrable f' MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      have hcont := hc.mono hsub_icc
      rw [← Set.uIcc_of_le hk_le] at hcont
      exact hcont.intervalIntegrable
    have hci : IntervalIntegrable (fun t : ℝ => (psiDef (k : ℝ) : ℂ) * f' t)
        MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := hf'i.const_mul _
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [MeasureTheory.ae_iff]
      have : {t : ℝ | ¬ t ≠ ((k + 1 : ℕ) : ℝ)} = {((k + 1 : ℕ) : ℝ)} := by ext; simp
      rw [this]
      exact MeasureTheory.measure_singleton _
    have hae_set : (fun t : ℝ => (psiDef (k : ℝ) : ℂ) * f' t) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))]
        (fun t : ℝ => (psiDef t : ℂ) * f' t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with t ht htne
      have hlt : t < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht.2 htne
      rw [psiDef_const_on_Ico k (le_of_lt ht.1) hlt]
    have hpsi_i : IntervalIntegrable (fun t : ℝ => (psiDef t : ℂ) * f' t)
        MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le] at hci ⊢
      exact hci.congr_fun_ae hae_set
    refine ⟨hpsi_i, ?_⟩
    have hftc : (∫ t : ℝ in (k : ℝ)..((k + 1 : ℕ) : ℝ), f' t) =
        f ((k + 1 : ℕ) : ℝ) - f (k : ℝ) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) hf'i
      rw [Set.uIcc_of_le hk_le] at ht
      exact hd t (hsub_icc ht)
    rw [← hftc, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_of_le hk_le]
    exact MeasureTheory.integral_congr_ae hae_set
  have hpsi_total :
      ∀ m : ℕ, 1 ≤ m → m ≤ K →
        IntervalIntegrable (fun t : ℝ => (psiDef t : ℂ) * f' t) MeasureTheory.volume 1 (m : ℝ) ∧
        (∑ k ∈ Finset.Icc 1 (m - 1),
            (psiDef (k : ℝ) : ℂ) * (f ((k + 1 : ℕ) : ℝ) - f (k : ℝ))) =
          ∫ t : ℝ in (1 : ℝ)..(m : ℝ), (psiDef t : ℂ) * f' t := by
    intro m hm1 hmK
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        simp
      · have hm1' : 1 ≤ m := by omega
        obtain ⟨hi_prev, hsum_prev⟩ := ih hm1' (by omega)
        obtain ⟨hstep_i, hstep_eq⟩ := hstep m hm1' (by omega)
        refine ⟨hi_prev.trans hstep_i, ?_⟩
        have hset : Finset.Icc 1 (m + 1 - 1) = insert m (Finset.Icc 1 (m - 1)) := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : m ∉ Finset.Icc 1 (m - 1) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hset, Finset.sum_insert hnot, hsum_prev, hstep_eq, add_comm,
          intervalIntegral.integral_add_adjacent_intervals hi_prev hstep_i]
  obtain ⟨hpsi_iK, hpsi_sumK⟩ := hpsi_total K hK le_rfl
  have hdisc := abel_disc_complex K hK f
  rw [hpsi_sumK] at hdisc
  have hsub_int :
      (∫ t : ℝ in (1 : ℝ)..(K : ℝ), ((psiDef t - t : ℝ) : ℂ) * f' t) =
        (∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t : ℂ) * f' t) -
          (∫ t : ℝ in (1 : ℝ)..(K : ℝ), (t : ℂ) * f' t) := by
    rw [← intervalIntegral.integral_sub hpsi_iK hint_tf']
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    push_cast
    ring
  rw [hdisc, hibp, hsub_int]
  push_cast
  ring

lemma abel_sum_vonMangoldt_fin_real {K : ℕ} (hK : 1 ≤ K) {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ), HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Icc (1 : ℝ) (K : ℝ))) :
    (∑ n ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt n * f (n : ℝ)) -
        (∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t) =
      (psiDef (K : ℝ) - (K : ℝ)) * f (K : ℝ) + f 1 -
        ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * f' t := by
  have hd_c : ∀ t ∈ Set.Icc (1 : ℝ) (K : ℝ),
      HasDerivAt (fun s : ℝ => (f s : ℂ)) (f' t : ℂ) t := fun t ht =>
    (hd t ht).ofReal_comp
  have hc_c : ContinuousOn (fun t : ℝ => (f' t : ℂ)) (Set.Icc (1 : ℝ) (K : ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn hc
  have h := abel_sum_vonMangoldt_fin_complex hK hd_c hc_c
  have hre := congr_arg Complex.re h
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hre
  have hsum_re :
      (∑ n ∈ Finset.Icc 1 K, (ArithmeticFunction.vonMangoldt n : ℂ) * (f (n : ℝ) : ℂ)).re =
        ∑ n ∈ Finset.Icc 1 K, ArithmeticFunction.vonMangoldt n * f (n : ℝ) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => by simp
  have hf_re : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), (f t : ℂ)).re =
      ∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t := by
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have herr_re : (∫ t : ℝ in (1 : ℝ)..(K : ℝ), ((psiDef t - t : ℝ) : ℂ) * (f' t : ℂ)).re =
      ∫ t : ℝ in (1 : ℝ)..(K : ℝ), (psiDef t - t) * f' t := by
    have : (fun t : ℝ => ((psiDef t - t : ℝ) : ℂ) * (f' t : ℂ)) =
        fun t : ℝ => (((psiDef t - t) * f' t : ℝ) : ℂ) := by
      ext t; push_cast; ring
    rw [this, intervalIntegral.integral_ofReal, Complex.ofReal_re]
  have hbdy_re : (((psiDef (K : ℝ) - (K : ℝ) : ℝ) : ℂ) * (f (K : ℝ) : ℂ)).re =
      (psiDef (K : ℝ) - (K : ℝ)) * f (K : ℝ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum_re, hf_re, herr_re, hbdy_re] at hre
  exact hre

lemma abel_sum_vonMangoldt_Ioi_complex {f f' : ℝ → ℂ}
    (hd : ∀ t : ℝ, 1 ≤ t → HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Set.Ici (1 : ℝ)))
    (hsum : Summable (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)))
    (hif : IntegrableOn f (Set.Ioi (0 : ℝ)) MeasureTheory.volume)
    (hie : IntegrableOn (fun t : ℝ => ((psiDef t - t : ℝ) : ℂ) * f' t)
      (Set.Ioi (1 : ℝ)) MeasureTheory.volume)
    (htend : Tendsto (fun K : ℕ => ((psiDef (K : ℝ) - (K : ℝ) : ℝ) : ℂ) * f (K : ℝ))
      atTop (𝓝 0)) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) -
        (∫ t : ℝ in Set.Ioi (0 : ℝ), f t) =
      f 1 - (∫ t : ℝ in (0 : ℝ)..1, f t) -
        ∫ t : ℝ in Set.Ioi (1 : ℝ), ((psiDef t - t : ℝ) : ℂ) * f' t := by
  have hif1 : IntegrableOn f (Set.Ioi (1 : ℝ)) MeasureTheory.volume :=
    hif.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have ht1 : Tendsto (fun K : ℕ => ∑ n ∈ Finset.Icc 1 K,
      (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) atTop
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ))) := by
    have hts := hsum.hasSum.tendsto_sum_nat
    have hshift : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (K + 1),
        (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) atTop
        (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ))) :=
      hts.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr fun K => ?_
    have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0 : 0 ∉ Finset.Icc 1 K := by simp
    rw [hrange, Finset.sum_insert h0]
    simp [ArithmeticFunction.map_zero]
  have ht2 : Tendsto (fun K : ℕ => ∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t) atTop
      (𝓝 (∫ t : ℝ in Set.Ioi (1 : ℝ), f t)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hif1 tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have ht3 : Tendsto (fun K : ℕ => ∫ t : ℝ in (1 : ℝ)..(K : ℝ),
      ((psiDef t - t : ℝ) : ℂ) * f' t) atTop
      (𝓝 (∫ t : ℝ in Set.Ioi (1 : ℝ), ((psiDef t - t : ℝ) : ℂ) * f' t)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hie tendsto_id).comp
      tendsto_natCast_atTop_atTop
  have hlhs := ht1.sub ht2
  have hrhs := (htend.add tendsto_const_nhds (b := f 1)).sub ht3
  have hev : (fun K : ℕ =>
      (∑ n ∈ Finset.Icc 1 K, (ArithmeticFunction.vonMangoldt n : ℂ) * f (n : ℝ)) -
        (∫ t : ℝ in (1 : ℝ)..(K : ℝ), f t)) =ᶠ[atTop]
      (fun K : ℕ =>
        ((psiDef (K : ℝ) - (K : ℝ) : ℝ) : ℂ) * f (K : ℝ) + f 1 -
          ∫ t : ℝ in (1 : ℝ)..(K : ℝ), ((psiDef t - t : ℝ) : ℂ) * f' t) := by
    filter_upwards [eventually_ge_atTop 1] with K hK
    exact abel_sum_vonMangoldt_fin_complex hK
      (fun t ht => hd t ht.1)
      (hc.mono fun t ht => ht.1)
  have heq := tendsto_nhds_unique (hlhs.congr' hev) hrhs
  simp only [zero_add] at heq
  have hsplit : (∫ t : ℝ in Set.Ioi (0 : ℝ), f t) =
      (∫ t : ℝ in (0 : ℝ)..1, f t) + ∫ t : ℝ in Set.Ioi (1 : ℝ), f t := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext t
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        by_cases h1 : t ≤ 1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨ht, _⟩ | ht) <;> linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]
      intro t ht1 ht2
      linarith [ht1.2, Set.mem_Ioi.mp ht2]
    have hif01 : IntegrableOn f (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
      hif.mono_set (fun t ht => ht.1)
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hif01 hif1,
      intervalIntegral.integral_of_le zero_le_one]
  rw [hsplit]
  linear_combination heq

/-! ### Elementary Gamma, exponential, and coefficient helpers -/

def aReal (N j : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else
    (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
      (1 - (n : ℝ) ^ (η - 5 / 2)) * ((n : ℝ) / (N : ℝ)) ^ (j + 1) *
      Real.exp (-84 * ((n : ℝ) / (N : ℝ)))

lemma aReal_nonneg {N j : ℕ} {η : ℝ} (hη : η ≤ 1 / 16) (n : ℕ) :
    0 ≤ aReal N j η n := by
  unfold aReal
  split_ifs with hn
  · exact le_rfl
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : (n : ℝ) ^ (η - 5 / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hsub : 0 ≤ 1 - (n : ℝ) ^ (η - 5 / 2) := by linarith
    have hv : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    positivity

lemma pow_mul_exp_neg_84_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ k * Real.exp (-84 * x) ≤ (k.factorial : ℝ) / (84 : ℝ) ^ k := by
  have hexp : (84 * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (84 * x) := by
    have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 84 * x) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hle : (84 * x) ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), (84 * x) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ => (84 * x) ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hle.trans h
  have h1 : (84 * x) ^ k ≤ Real.exp (84 * x) * (k.factorial : ℝ) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))).mp hexp
  rw [mul_pow] at h1
  rw [show (-84 : ℝ) * x = -(84 * x) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
  have hpos : 0 < Real.exp (84 * x) := Real.exp_pos _
  have h2 : (84 : ℝ) ^ k * x ^ k * (Real.exp (84 * x))⁻¹ ≤ (k.factorial : ℝ) := by
    rw [mul_inv_le_iff₀ hpos]
    linarith
  linarith

lemma gamma_rpow_integral_real {s : ℝ} (hs : 0 < s) :
    (∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-84 * x)) =
      (84 : ℝ) ^ (-s) * Real.Gamma s := by
  have h := ConcentratedKernel84.transform_eq (s := (s : ℂ)) (r := (84 : ℂ))
    (by simpa using hs) (by norm_num)
  have hre := congr_arg Complex.re h
  have hlhs : (ConcentratedKernel84.transform (s : ℂ) (84 : ℂ)).re =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), x ^ (s - 1) * Real.exp (-84 * x) := by
    unfold ConcentratedKernel84.transform ConcentratedKernel84.kernel
    have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(84 : ℂ) * (x : ℂ)))
        (Set.Ioi (0 : ℝ)) MeasureTheory.volume :=
      ConcentratedKernel84.kernel_integrable (by simpa using hs) (by norm_num)
    have hcomm : (∫ x : ℝ in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(84 : ℂ) * (x : ℂ))).re =
        ∫ x : ℝ in Set.Ioi (0 : ℝ),
          ((x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(84 : ℂ) * (x : ℂ))).re := by
      exact (Complex.reCLM.integral_comp_comm hint).symm
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hc1 : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
      rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow hx_pos.le]
    have hc2 : Complex.exp (-(84 : ℂ) * (x : ℂ)) = ((Real.exp (-84 * x) : ℝ) : ℂ) := by
      rw [show -(84 : ℂ) * (x : ℂ) = ((-84 * x : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
    rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs : ((84 : ℂ) ^ (-(s : ℂ)) * Complex.Gamma (s : ℂ)).re =
      (84 : ℝ) ^ (-s) * Real.Gamma s := by
    have hc1 : (84 : ℂ) ^ (-(s : ℂ)) = (((84 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring,
        show (84 : ℂ) = ((84 : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow (by norm_num)]
    rw [hc1, Complex.Gamma_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

lemma gamma_rpow_integrableOn {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (s - 1) * Real.exp (-84 * x))
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := by
  have hint := ConcentratedKernel84.kernel_integrable (s := (s : ℂ)) (r := (84 : ℂ))
    (by simpa using hs) (by norm_num)
  have hre : IntegrableOn (fun x : ℝ => (ConcentratedKernel84.kernel (s : ℂ) (84 : ℂ) x).re)
      (Set.Ioi (0 : ℝ)) MeasureTheory.volume := Complex.reCLM.integrable_comp hint
  refine hre.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  unfold ConcentratedKernel84.kernel
  have hc1 : (x : ℂ) ^ ((s : ℂ) - 1) = ((x ^ (s - 1) : ℝ) : ℂ) := by
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hx_pos.le]
  have hc2 : Complex.exp (-(84 : ℂ) * (x : ℂ)) = ((Real.exp (-84 * x) : ℝ) : ℂ) := by
    rw [show -(84 : ℂ) * (x : ℂ) = ((-84 * x : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_exp]
  dsimp only
  rw [hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma gamma_nat_le_two_mul_half (j : ℕ) :
    Real.Gamma ((j : ℝ) + 1) ≤ 2 * Real.Gamma ((j : ℝ) + 3 / 2) := by
  induction j with
  | zero =>
    have h1 : Real.Gamma ((0 : ℕ) + 1 : ℝ) = 1 := by simp
    have h2 : Real.Gamma ((0 : ℕ) + 3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show ((0 : ℕ) : ℝ) + 3 / 2 = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [h1, h2]
    have hpi : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
      linarith [Real.pi_gt_three]
    linarith
  | succ j ih =>
    have h1 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 1) = ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) := by
      rw [show (((j + 1 : ℕ) : ℝ) + 1) = ((j : ℝ) + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    have h2 : Real.Gamma (((j + 1 : ℕ) : ℝ) + 3 / 2) =
        ((j : ℝ) + 3 / 2) * Real.Gamma ((j : ℝ) + 3 / 2) := by
      rw [show (((j + 1 : ℕ) : ℝ) + 3 / 2) = ((j : ℝ) + 3 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [h1, h2]
    have hgp : 0 ≤ Real.Gamma ((j : ℝ) + 3 / 2) := (Real.Gamma_pos_of_pos (by positivity)).le
    have hstep1 : ((j : ℝ) + 1) * Real.Gamma ((j : ℝ) + 1) ≤
        ((j : ℝ) + 1) * (2 * Real.Gamma ((j : ℝ) + 3 / 2)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have hstep2 : ((j : ℝ) + 1) * (2 * Real.Gamma ((j : ℝ) + 3 / 2)) ≤
        2 * (((j : ℝ) + 3 / 2) * Real.Gamma ((j : ℝ) + 3 / 2)) := by
      nlinarith
    exact hstep1.trans hstep2

lemma summable_aReal {N j : ℕ} (hN : 0 < N) {η : ℝ} (hη : η ≤ 1 / 16) :
    Summable (aReal N j η) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let C : ℝ := ((j + 4).factorial : ℝ) / (84 : ℝ) ^ (j + 4) * (N : ℝ) ^ 3
  have hdom : Summable (fun n : ℕ => C / ((n : ℝ) ^ 2)) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
  refine Summable.of_nonneg_of_le (aReal_nonneg hη) (fun n => ?_) hdom
  by_cases hn : n = 0
  · subst hn
    simp [aReal]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    unfold aReal
    simp only [hn, ite_false]
    have hlog : ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      have h2 : Real.log (n : ℝ) ≤ (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos hn_pos
        linarith
      have hsq : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]
        linarith
      exact (div_le_self (by positivity) hsq).trans (h1.trans h2)
    have hsub : 1 - (n : ℝ) ^ (η - 5 / 2) ≤ 1 := by
      have : 0 ≤ (n : ℝ) ^ (η - 5 / 2) := Real.rpow_nonneg hn_pos.le _
      linarith
    have hsub_nn : 0 ≤ 1 - (n : ℝ) ^ (η - 5 / 2) := by
      have := Real.rpow_le_one_of_one_le_of_nonpos hn1 (show η - 5 / 2 ≤ 0 by linarith)
      linarith
    have hpow := pow_mul_exp_neg_84_le (j + 4) (x := (n : ℝ) / (N : ℝ)) (by positivity)
    have hexp_split :
        ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) =
          (((n : ℝ) / (N : ℝ)) ^ (j + 4) * Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) *
            ((N : ℝ) ^ 3 / (n : ℝ) ^ 3) := by
      rw [div_pow, div_pow]
      field_simp [hn_pos.ne', hN_pos.ne']
      ring
    calc
      (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
          (1 - (n : ℝ) ^ (η - 5 / 2)) * ((n : ℝ) / (N : ℝ)) ^ (j + 1) *
          Real.exp (-84 * ((n : ℝ) / (N : ℝ)))
          ≤ (n : ℝ) * 1 * (((n : ℝ) / (N : ℝ)) ^ (j + 1) *
            Real.exp (-84 * ((n : ℝ) / (N : ℝ)))) := by
        have h1 : (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)) *
            (1 - (n : ℝ) ^ (η - 5 / 2)) ≤ (n : ℝ) * 1 :=
          mul_le_mul hlog hsub hsub_nn hn_pos.le
        have h2 : 0 ≤ ((n : ℝ) / (N : ℝ)) ^ (j + 1) * Real.exp (-84 * ((n : ℝ) / (N : ℝ))) := by
          positivity
        nlinarith
      _ ≤ (n : ℝ) * (((j + 4).factorial : ℝ) / (84 : ℝ) ^ (j + 4) * ((N : ℝ) ^ 3 / (n : ℝ) ^ 3)) := by
        rw [mul_one, hexp_split]
        gcongr
      _ = C / (n : ℝ) ^ 2 := by
        dsimp only [C]
        field_simp [hn_pos.ne']

end
end RefuteMatchingBudget
