import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.RiemannZeta.AsymptoticsAndMeansPart1

open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.RiemannZeta

section MeanSquareCriticalHalfPlane

theorem tendsto_mean_sq_riemannZeta_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * T)) *
        ∫ t in (-T)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ (-2 * σ))) := by
  have heq : (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) =
      fun t : ℝ ↦ ‖LSeries (1 : ℕ → ℂ) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    ext t
    have hs : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [hσ]
    rw [LSeries_one_eq_riemannZeta hs]
  rw [heq]
  have habs : LSeries.abscissaOfAbsConv (1 : ℕ → ℂ) < (σ : EReal) := by
    rw [LSeries.abscissaOfAbsConv_one]
    exact EReal.coe_lt_coe_iff.mpr hσ
  have h := tendsto_mean_sq_LSeries_of_abscissaOfAbsConv_lt habs (Or.inl (by linarith))
  simpa using h

lemma smAM_one_sub_inv_add_le_half_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) :=
    Real.one_sub_inv_le_log_of_pos (by linarith)
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    have hpos : 0 < 1 + x := by linarith
    have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by
      field_simp [hpos.ne']
      ring
    rw [heq]
    exact div_le_div_of_nonneg_left hx0 hpos (by linarith)
  exact h2.trans h1

lemma smAM_sum_Icc_one_rpow_neg_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) ≤ 1 + (N : ℝ) ^ (1 - α) / (1 - α) := by
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-α) =
      1 + ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-α) := by
    rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons, Nat.cast_one, Real.one_rpow]
    rfl
  rw [hsplit]
  gcongr
  have hterm (n : ℕ) (hn : 2 ≤ n) : (n : ℝ) ^ (-α) ≤ ∫ u in ((n : ℝ) - 1)..(n : ℝ), u ^ (-α) := by
    have hconst : (n : ℝ) ^ (-α) = ∫ _ in ((n : ℝ) - 1)..(n : ℝ), (n : ℝ) ^ (-α) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (-α)) (Set.Icc ((n : ℝ) - 1) n) := by
      refine continuousOn_of_forall_continuousAt fun u hu ↦ ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hu_pos : 0 < u := by linarith [hu.1]
      exact continuousAt_id.rpow_const (Or.inl hu_pos.ne')
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc (by linarith)) fun u hu ↦ ?_
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) hu.2 (by linarith)
  have hsum_int : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-α) ≤
      ∑ n ∈ Finset.Icc 2 N, ∫ u in ((n : ℝ) - 1)..(n : ℝ), u ^ (-α) :=
    Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_Icc.mp hn).1
  have htele (M : ℕ) (hM : 1 ≤ M) : ∑ n ∈ Finset.Icc 2 M, ∫ u in ((n : ℝ) - 1)..(n : ℝ), u ^ (-α) =
      ∫ u in (1 : ℝ)..(M : ℝ), u ^ (-α) := by
    induction M with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hM with hk1 | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hk1' : 1 ≤ k := by omega
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hk1', Nat.cast_add, Nat.cast_one,
          show ((k : ℝ) + 1) - 1 = k by ring, add_comm]
        have h1k : ContinuousOn (fun u : ℝ ↦ u ^ (-α)) (Set.Icc (1 : ℝ) k) :=
          continuousOn_of_forall_continuousAt fun u hu ↦ by
            have hu_pos : 0 < u := by linarith [hu.1]
            exact continuousAt_id.rpow_const (Or.inl hu_pos.ne')
        have hkk : ContinuousOn (fun u : ℝ ↦ u ^ (-α)) (Set.Icc (k : ℝ) (k + 1)) :=
          continuousOn_of_forall_continuousAt fun u hu ↦ by
            have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1'
            have hu_pos : 0 < u := by linarith [hu.1]
            exact continuousAt_id.rpow_const (Or.inl hu_pos.ne')
        exact intervalIntegral.integral_add_adjacent_intervals
          (h1k.intervalIntegrable_of_Icc (Nat.one_le_cast.mpr hk1'))
          (hkk.intervalIntegrable_of_Icc (by linarith))
  have hint_eval : ∫ u in (1 : ℝ)..(N : ℝ), u ^ (-α) = ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hN)] at h; linarith [h.1]⟩)]
    simp only [Real.one_rpow, show -α + 1 = 1 - α by ring]
  have hle_end : ((N : ℝ) ^ (1 - α) - 1) / (1 - α) ≤ (N : ℝ) ^ (1 - α) / (1 - α) :=
    div_le_div_of_nonneg_right (by linarith) (by linarith)
  exact hsum_int.trans ((htele N hN).trans hint_eval |>.trans_le hle_end)

lemma smAM_harmonic_Icc_one_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n ≤ 1 + Real.log N := by
  have hsplit : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n = 1 + ∑ n ∈ Finset.Icc 2 N, (1 : ℝ) / n := by
    rw [Finset.Icc_eq_cons_Ioc hN, Finset.sum_cons, Nat.cast_one, div_one]
    rfl
  rw [hsplit]
  gcongr
  have hterm (n : ℕ) (hn : 2 ≤ n) : 1 / (n : ℝ) ≤ ∫ u in ((n : ℝ) - 1)..(n : ℝ), 1 / u := by
    have hn_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hconst : 1 / (n : ℝ) = ∫ _ in ((n : ℝ) - 1)..(n : ℝ), 1 / (n : ℝ) := by
      simp [intervalIntegral.integral_const]
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
    · exact intervalIntegral.intervalIntegrable_one_div (fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1]) (by fun_prop)
    · intro u hu
      exact one_div_le_one_div_of_le (lt_of_lt_of_le hn_pos hu.1) hu.2
  have hsum_le : ∑ n ∈ Finset.Icc 2 N, (1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc 2 N, ∫ u in ((n : ℝ) - 1)..(n : ℝ), 1 / u :=
    Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_Icc.mp hn).1
  have htele (M : ℕ) (hM : 1 ≤ M) : ∑ n ∈ Finset.Icc 2 M, ∫ u in ((n : ℝ) - 1)..(n : ℝ), 1 / u =
      ∫ u in (1 : ℝ)..(M : ℝ), 1 / u := by
    induction M with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hM with hk1 | hk_gt
      · have hk0 : k = 0 := by omega
        subst hk0; simp
      · have hk1' : 1 ≤ k := by omega
        have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih hk1', Nat.cast_add, Nat.cast_one,
          show ((k : ℝ) + 1) - 1 = k by ring, add_comm]
        exact intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegral.intervalIntegrable_one_div (fun u hu ↦ by
            rw [Set.uIcc_of_le (Nat.one_le_cast.mpr hk1')] at hu; linarith [hu.1]) (by fun_prop))
          (intervalIntegral.intervalIntegrable_one_div (fun u hu ↦ by
            rw [Set.uIcc_of_le (by linarith : (k : ℝ) ≤ k + 1)] at hu
            have hk1r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1'
            linarith [hu.1]) (by fun_prop))
  have hint_log : ∫ u in (1 : ℝ)..(N : ℝ), 1 / u = Real.log N := by
    rw [integral_one_div_of_pos zero_lt_one (Nat.cast_pos.mpr hN), div_one]
  exact hsum_le.trans_eq ((htele N hN).trans hint_log)

theorem offDiag_dirichlet_sum_bound_of_ge_half {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (if m = n then 0 else 2 * (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) / |Real.log n - Real.log m|) ≤
      (4 / Real.log 2) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ)) ^ 2 +
        8 * (1 + Real.log N) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) := by
  let f : ℕ → ℕ → ℝ := fun m n ↦
    if m = n then 0 else 2 * (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) / |Real.log n - Real.log m|
  have hf_symm : ∀ m n : ℕ, f m n = f n m := fun m n ↦ by
    by_cases h : m = n
    · subst h; simp [f]
    · simp only [f, h, ↓reduceIte, Ne.symm h, abs_sub_comm]
      ring
  have hdiag_split : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, f m n =
      2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N, f m n := by
    have hsplit_pair : ∀ m ∈ Finset.Icc 1 N,
        ∑ n ∈ Finset.Icc 1 N, f m n =
          (∑ n ∈ Finset.Ico 1 m, f m n) + ∑ n ∈ Finset.Ioc m N, f m n := by
      intro m hm
      have h1m : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      have hset : Finset.Icc 1 N = Finset.Ico 1 m ∪ insert m (Finset.Ioc m N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_insert,
          Finset.mem_Ioc]; omega
      rw [hset, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1; simp only [Finset.mem_insert, Finset.mem_Ioc] at hk2
        omega), Finset.sum_insert (by simp)]
      simp only [f, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl hsplit_pair, Finset.sum_add_distrib]
    have hswap : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico 1 m, f m n =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ioc n N, f n m := by
      have hid1 : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ico 1 m, f m n =
          ∑ x ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), if x.2 < x.1 then f x.1 x.2 else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [← Finset.sum_filter]
        have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
        refine Finset.sum_congr (by ext n; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      have hid2 : ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Ioc n N, f n m =
          ∑ x ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N), if x.1 < x.2 then f x.1 x.2 else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [← Finset.sum_filter]
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        refine Finset.sum_congr (by ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]; omega)
          fun _ _ ↦ rfl
      rw [hid1, hid2]
      refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_Icc] at hx ⊢
        exact ⟨hx.2, hx.1⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro b hb
        simp only [Finset.mem_product, Finset.mem_Icc] at hb ⊢
        exact ⟨(b.2, b.1), ⟨hb.2, hb.1⟩, rfl⟩
      · intro x _; split_ifs <;> [exact hf_symm x.1 x.2; rfl]
    rw [hswap, two_mul]
  have hinner_bd : ∀ m ∈ Finset.Icc 1 N,
      ∑ n ∈ Finset.Ioc m N, f m n ≤
        (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) +
          4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hsplit_n : Finset.Ioc m N ⊆ Finset.Ioc m (min (2 * m - 1) N) ∪ Finset.Icc (2 * m) N := by
      intro n hn
      simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_Icc] at hn ⊢
      omega
    have h1_part : ∑ n ∈ Finset.Icc (2 * m) N, f m n ≤
        (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) := by
      have hterm : ∀ n ∈ Finset.Icc (2 * m) N,
          f m n ≤ (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := by
        intro n hn
        have hn_ge : 2 * m ≤ n := (Finset.mem_Icc.mp hn).1
        have hne : m ≠ n := by omega
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have h2mn : (2 : ℝ) * m ≤ n := by exact_mod_cast hn_ge
        have hlog_ge : Real.log 2 ≤ |Real.log n - Real.log m| := by
          have hlog_sub : Real.log 2 ≤ Real.log n - Real.log m := by
            rw [← Real.log_div hn_pos.ne' hm_pos.ne']
            exact Real.log_le_log zero_lt_two ((le_div_iff₀ hm_pos).mpr h2mn)
          exact hlog_sub.trans (le_abs_self _)
        dsimp only [f]
        simp only [hne, ↓reduceIte]
        calc
          2 * (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) / |Real.log n - Real.log m|
              ≤ 2 * (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) (Real.log_pos one_lt_two) hlog_ge
          _ = (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := by ring
      calc
        ∑ n ∈ Finset.Icc (2 * m) N, f m n
            ≤ ∑ n ∈ Finset.Icc (2 * m) N,
                (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := Finset.sum_le_sum hterm
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by
            have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
            positivity)
          intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        _ = (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h2_part : ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N), f m n ≤
        4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ) := by
      have hterm : ∀ n ∈ Finset.Ioc m (min (2 * m - 1) N),
          f m n ≤ 4 * (m : ℝ) ^ (1 - 2 * σ) * (1 / ((n - m : ℕ) : ℝ)) := by
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        have hne : m ≠ n := by omega
        have hmn_lt : n < 2 * m := by omega
        have hrm_le : ((n - m : ℕ) : ℝ) / m ≤ 1 := by
          rw [div_le_one hm_pos]
          exact_mod_cast (by omega : n - m ≤ m)
        have hrm_nn : 0 ≤ ((n - m : ℕ) : ℝ) / m := by positivity
        have hlog_lb : ((n - m : ℕ) : ℝ) / (2 * m) ≤ |Real.log n - Real.log m| := by
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have hdiv_eq : (n : ℝ) / m = 1 + ((n - m : ℕ) : ℝ) / m := by
            rw [Nat.cast_sub hn.1.le]
            field_simp [hm_pos.ne']
            ring
          have hlog_sub := smAM_one_sub_inv_add_le_half_mul hrm_nn hrm_le
          rw [← hdiv_eq, Real.log_div hn_pos.ne' hm_pos.ne'] at hlog_sub
          have heq : (((n - m : ℕ) : ℝ) / m) / 2 = ((n - m : ℕ) : ℝ) / (2 * m) := by ring
          rw [heq] at hlog_sub
          exact hlog_sub.trans (le_abs_self _)
        have hn_rpow : (n : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hn.1.le) (by linarith)
        have hpow_comb : (m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 * m) = 2 * (m : ℝ) ^ (1 - 2 * σ) := by
          have hm_r : (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          calc
            (m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 * m)
                = 2 * ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (m : ℝ) ^ (1 : ℝ)) := by
              rw [← hm_r]; ring
            _ = 2 * (m : ℝ) ^ (-σ + -σ + 1) := by
              rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
            _ = 2 * (m : ℝ) ^ (1 - 2 * σ) := by congr 2; ring
        have hdiff_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
        dsimp only [f]
        simp only [hne, ↓reduceIte]
        calc
          2 * (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ) / |Real.log n - Real.log m|
              ≤ 2 * (m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) / (((n - m : ℕ) : ℝ) / (2 * m)) := by
            refine div_le_div₀ (by positivity) (by gcongr) (by positivity) hlog_lb
          _ = 2 * ((m : ℝ) ^ (-σ) * (m : ℝ) ^ (-σ) * (2 * m)) * (1 / ((n - m : ℕ) : ℝ)) := by
            field_simp [hm_pos.ne', hdiff_pos.ne']
          _ = 4 * (m : ℝ) ^ (1 - 2 * σ) * (1 / ((n - m : ℕ) : ℝ)) := by
            rw [hpow_comb]; ring
      calc
        ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N), f m n
            ≤ ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N),
                4 * (m : ℝ) ^ (1 - 2 * σ) * (1 / ((n - m : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = 4 * (m : ℝ) ^ (1 - 2 * σ) *
              ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N), (1 / ((n - m : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
        _ = 4 * (m : ℝ) ^ (1 - 2 * σ) *
              ∑ r ∈ Finset.image (fun n ↦ n - m) (Finset.Ioc m (min (2 * m - 1) N)),
                (1 : ℝ) / r := by
          congr 1
          rw [Finset.sum_image]
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_Ioc] at ha hb
          dsimp only at hab
          omega
        _ ≤ 4 * (m : ℝ) ^ (1 - 2 * σ) * ∑ r ∈ Finset.Icc 1 N, (1 : ℝ) / r := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)) (by positivity)
          intro r hr
          simp only [Finset.mem_image, Finset.mem_Ioc] at hr
          rcases hr with ⟨n, hn, rfl⟩
          simp only [Finset.mem_Icc]
          omega
        _ ≤ 4 * (m : ℝ) ^ (1 - 2 * σ) * (1 + Real.log N) := by
          gcongr
          exact smAM_harmonic_Icc_one_le hN
        _ = 4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ) := by ring
    have hdisj : Disjoint (Finset.Ioc m (min (2 * m - 1) N)) (Finset.Icc (2 * m) N) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Ioc] at hn1
      simp only [Finset.mem_Icc] at hn2
      omega
    calc
      ∑ n ∈ Finset.Ioc m N, f m n
          ≤ ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N) ∪ Finset.Icc (2 * m) N, f m n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit_n (fun _ _ _ ↦ by dsimp [f]; split_ifs <;> positivity)
      _ = ∑ n ∈ Finset.Ioc m (min (2 * m - 1) N), f m n + ∑ n ∈ Finset.Icc (2 * m) N, f m n :=
        Finset.sum_union hdisj
      _ ≤ 4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ) +
            (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) :=
        id <| add_le_add h2_part h1_part
      _ = (2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) +
            4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ) := by ring
  rw [hdiag_split]
  calc
    2 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Ioc m N, f m n
        ≤ 2 * ∑ m ∈ Finset.Icc 1 N,
            ((2 / Real.log 2) * ((m : ℝ) ^ (-σ) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)) +
              4 * (1 + Real.log N) * (m : ℝ) ^ (1 - 2 * σ)) := by
      gcongr with m hm
      exact hinner_bd m hm
    _ = (4 / Real.log 2) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ)) ^ 2 +
          8 * (1 + Real.log N) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      ring

lemma smAM_log_le_inv_eps_rpow {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ (1 / ε) * u ^ ε := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1 : Real.log (u ^ ε) ≤ u ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ε)
  rw [Real.log_rpow hu_pos] at h1
  have h2 : ε * Real.log u ≤ u ^ ε := by linarith
  have h3 : Real.log u ≤ u ^ ε / ε := (le_div_iff₀ hε).mpr (by linarith)
  simpa [div_eq_mul_inv, mul_comm] using h3

lemma smAM_tendsto_rpow_sub_one_div_self {γ : ℝ} (hγ : γ < 1) :
    Tendsto (fun T : ℝ ↦ (T + 1) ^ γ / T) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℝ ↦ (T + 1) ^ (γ - 1)) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - γ)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_id)).congr fun T ↦ by
      dsimp; rw [show -(1 - γ) = γ - 1 by ring]
  have hratio : Tendsto (fun T : ℝ ↦ (T + 1) / T) atTop (𝓝 1) := by
    have h1 : Tendsto (fun T : ℝ ↦ (1 : ℝ) + 1 / T) atTop (𝓝 (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    field_simp [hT.ne']
  have hmul := hpow.mul hratio
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hTp1 : 0 < T + 1 := by linarith
  have hadd : (T + 1) ^ (γ - 1) * (T + 1) = (T + 1) ^ γ := by
    rw [← Real.rpow_add_one hTp1.ne']
    congr 1; ring
  calc
    (T + 1) ^ (γ - 1) * ((T + 1) / T) = ((T + 1) ^ (γ - 1) * (T + 1)) / T := by ring
    _ = (T + 1) ^ γ / T := by rw [hadd]

lemma continuous_dirichletPoly_one (N : ℕ) (σ : ℝ) :
    Continuous fun t : ℝ ↦ dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I) := by
  induction N with
  | zero =>
    have h0 : (fun t : ℝ ↦ dirichletPoly (fun _ ↦ 1) 0 ((σ : ℂ) + (t : ℂ) * I)) = fun _ ↦ 0 := by
      ext t; simp [dirichletPoly]
    rw [h0]
    exact continuous_const
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
    have hfn : (fun t : ℝ ↦ dirichletPoly (fun _ ↦ 1) (N + 1) ((σ : ℂ) + (t : ℂ) * I)) =
        fun t : ℝ ↦ ((N + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) +
          dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I) := by
      ext t
      simp only [dirichletPoly, hsplit, Finset.sum_insert hnot, one_mul]
    rw [hfn]
    have hne : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hterm : Continuous fun t : ℝ ↦ ((N + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)) := by
      have heq : (fun t : ℝ ↦ ((N + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))) =
          fun t : ℝ ↦ Complex.exp (Complex.log ((N + 1 : ℕ) : ℂ) * (-((σ : ℂ) + (t : ℂ) * I))) := by
        ext t; rw [Complex.cpow_def_of_ne_zero hne]
      rw [heq]
      fun_prop
    exact hterm.add ih

lemma smAM_continuousOn_riemannZeta_Icc {σ a b : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I)) (Set.Icc a b) := by
  intro t ht
  have ht1 : 1 ≤ t := ha.trans ht.1
  have hne1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp at him
    linarith
  have hlin : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz : ContinuousAt riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
    (differentiableAt_riemannZeta hne1).continuousAt
  exact (hz.comp_of_eq (hlin.continuousAt (x := t)) rfl).continuousWithinAt

lemma continuous_riemannZeta_half :
    Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hne1 : ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hlin : Continuous fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz : ContinuousAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    (differentiableAt_riemannZeta hne1).continuousAt
  exact hz.comp_of_eq (hlin.continuousAt (x := t)) rfl

lemma smAM_dirichletPoly_even_integral (N : ℕ) (σ : ℝ) {T : ℝ} :
    ∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      2 * ∫ t in (0 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  have hcont_poly : Continuous fun t : ℝ ↦
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    Continuous.pow (continuous_dirichletPoly_one N σ).norm 2
  have heven : ∀ t : ℝ,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (-t : ℂ) * I)‖ ^ 2 =
        ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    intro t
    have hconj : dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (-t : ℂ) * I) =
        conj (dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)) := by
      simp only [dirichletPoly, one_mul, map_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at hn; omega)
      rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, ← Complex.exp_conj]
      congr 1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      simp only [map_mul, map_neg, map_add, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj, Complex.norm_conj]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont_poly.intervalIntegrable (μ := volume) (-T) 0)
    (hcont_poly.intervalIntegrable (μ := volume) 0 T)
  rw [← hsplit]
  have href : ∫ t in (-T)..0, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    calc
      ∫ t in (-T)..0, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
          = ∫ t in (-T)..(-0), ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [neg_zero]
      _ = ∫ t in (0 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 :=
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
          (f := fun t : ℝ ↦ ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)).symm
      _ = ∫ t in (0 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by simpa only [Complex.ofReal_neg] using heven t
  rw [href, two_mul]

lemma smAM_dirichletPoly_half_gt_diff_le {σ α β : ℝ} (hσ : 1 / 2 < σ)
    (hα_nn : 0 ≤ α) (hα_lt1 : α < 1) (hα_le : α ≤ σ) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hβ_le : β ≤ 2 * σ - 1) {T : ℝ} (hT : 1 ≤ T) :
    |(1 / T) * (∫ t in (1 : ℝ)..T,
          ‖dirichletPoly (fun _ ↦ 1) (Nat.floor T + 1) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor T + 1), (n : ℝ) ^ (-2 * σ)| ≤
      (2 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T +
        (4 * (1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)) / T +
          (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T) := by
  have hT_pos : 0 < T := by linarith
  have hTp1 : 1 ≤ T + 1 := by linarith
  let N : ℕ := Nat.floor T + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hN_le : (N : ℝ) ≤ T + 1 := by
    have := Nat.floor_le (by linarith : 0 ≤ T)
    push_cast [N]
    linarith
  have hcont_poly : Continuous fun t : ℝ ↦
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    Continuous.pow (continuous_dirichletPoly_one N σ).norm 2
  have hsum_alpha : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ) ≤
      1 + (T + 1) ^ (1 - α) / (1 - α) := by
    calc
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ)
          ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-α) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hm).1) (by linarith)
      _ ≤ 1 + (N : ℝ) ^ (1 - α) / (1 - α) :=
        smAM_sum_Icc_one_rpow_neg_le hα_nn hα_lt1 N hN1
      _ ≤ 1 + (T + 1) ^ (1 - α) / (1 - α) := by
        gcongr
  have hsum_beta : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) ≤
      1 + (T + 1) ^ (1 - β) / (1 - β) := by
    calc
      ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ)
          ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-β) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Finset.mem_Icc.mp hm).1) (by linarith)
      _ ≤ 1 + (N : ℝ) ^ (1 - β) / (1 - β) :=
        smAM_sum_Icc_one_rpow_neg_le hβ_pos.le hβ_lt1 N hN1
      _ ≤ 1 + (T + 1) ^ (1 - β) / (1 - β) := by
        gcongr
  have hlogN_bd : 1 + Real.log (N : ℝ) ≤ 1 + (2 / β) * (T + 1) ^ (β / 2) := by
    have hlog1 : Real.log (N : ℝ) ≤ Real.log (T + 1) :=
      Real.log_le_log (by positivity) hN_le
    have hlog2 := smAM_log_le_inv_eps_rpow (half_pos hβ_pos) hTp1
    rw [one_div_div] at hlog2
    linarith
  have hoff := offDiag_dirichlet_sum_bound_of_ge_half (by linarith : 1 / 2 ≤ σ) N hN1
  have hpoly_symm := integral_norm_sq_dirichletPoly_sub_diag_le (fun _ ↦ 1) N σ T
  simp only [norm_one, one_pow, one_mul, mul_one] at hpoly_symm
  have hoff_div :
      ‖(∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)‖ / (2 * T) ≤
        (2 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T +
          4 * (1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)) / T := by
    have h1_le : (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ)) ^ 2 ≤
        (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 := by
      have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact pow_le_pow_left₀ hnn hsum_alpha 2
    have h2_le : (1 + Real.log (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) ≤
        (1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)) := by
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact mul_le_mul hlogN_bd hsum_beta hsum_nn (by positivity)
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hnum_le :
        ‖(∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
            2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)‖ ≤
          (4 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 +
            8 * ((1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β))) := by
      have hterm1 : (4 / Real.log 2) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-σ)) ^ 2 ≤
          (4 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 :=
        mul_le_mul_of_nonneg_left h1_le (by positivity)
      have hterm2 : 8 * (1 + Real.log (N : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * σ) ≤
          8 * ((1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h2_le (by norm_num)
      linarith [hpoly_symm, hoff, hterm1, hterm2]
    calc
      _ ≤ ((4 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 +
            8 * ((1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)))) / (2 * T) :=
        div_le_div_of_nonneg_right hnum_le (by linarith)
      _ = _ := by ring
  have hint_01_le : (∫ t in (0 : ℝ)..1,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) / T ≤
        (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T := by
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 := fun t _ ↦ by
      have hnorm : ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) := by
        calc
          ‖∑ n ∈ Finset.Icc 1 N, (1 : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖
              ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))‖ := by
            simpa only [one_mul] using norm_sum_le _ _
          _ = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            rw [Complex.norm_natCast_cpow_of_pos hn1]
            simp
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hsum_alpha) 2
    have hint_le : ∫ t in (0 : ℝ)..1,
        ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 := by
      have hconst : ∫ _ in (0 : ℝ)..1, (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 =
          (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 := by
        simp [intervalIntegral.integral_const]
      rw [← hconst]
      exact intervalIntegral.integral_mono_on (by norm_num) (hcont_poly.intervalIntegrable 0 1)
        intervalIntegrable_const hpt
    exact div_le_div_of_nonneg_right hint_le hT_pos.le
  have hint_01_nn : 0 ≤ ∫ t in (0 : ℝ)..1,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hsplit_0T : ∫ t in (0 : ℝ)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      (∫ t in (0 : ℝ)..1, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
        ∫ t in (1 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_poly.intervalIntegrable (μ := volume) 0 1)
      (hcont_poly.intervalIntegrable (μ := volume) 1 T)).symm
  have heq_main :
      (1 / T) * (∫ t in (1 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ) =
        ((∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
            2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)) / (2 * T) -
          (∫ t in (0 : ℝ)..1, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) / T := by
    have halg : ∀ a b c : ℝ, (1 / T) * b - c = (2 * (a + b) - 2 * T * c) / (2 * T) - a / T := by
      intro a b c; field_simp [hT_pos.ne']; ring
    rw [smAM_dirichletPoly_even_integral N σ, hsplit_0T]
    exact halg
      (∫ t in (0 : ℝ)..1, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (∫ t in (1 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ))
  rw [heq_main]
  have hsub := abs_sub
    (((∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)) / (2 * T))
    ((∫ t in (0 : ℝ)..1, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) / T)
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * T),
    abs_of_nonneg (div_nonneg hint_01_nn hT_pos.le),
    ← Real.norm_eq_abs ((∫ t in (-T)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ))] at hsub
  linarith [hsub, hoff_div, hint_01_le]

lemma smAM_tendsto_mean_sq_dirichletPoly_of_half_lt {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (1 : ℝ)..T,
        ‖dirichletPoly (fun _ ↦ 1) (Nat.floor T + 1) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 * σ))) := by
  let S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 * σ)
  have hsumm_S : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-2 * σ) := by
    have h := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2 * σ)
    refine (summable_nat_add_iff 1).mpr h |>.congr fun n ↦ ?_
    rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg _), neg_mul]
    push_cast
    rfl
  let α : ℝ := min σ (3 / 4)
  have hα_half : 1 / 2 < α := lt_min hσ (by norm_num)
  have hα_lt1 : α < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hα_le : α ≤ σ := min_le_left _ _
  let β : ℝ := min (2 * σ - 1) (1 / 2)
  have hβ_pos : 0 < β := lt_min (by linarith) (by norm_num)
  have hβ_lt1 : β < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβ_le : β ≤ 2 * σ - 1 := min_le_left _ _
  let rem1 : ℝ → ℝ := fun T ↦
    (2 / Real.log 2) * (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T
  let rem2 : ℝ → ℝ := fun T ↦
    4 * (1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)) / T
  let rem3 : ℝ → ℝ := fun T ↦
    (1 + (T + 1) ^ (1 - α) / (1 - α)) ^ 2 / T
  have hlim_rem1 : Tendsto rem1 atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℝ ↦
        (4 / Real.log 2) * ((1 : ℝ) / T) +
          (4 / (Real.log 2 * (1 - α) ^ 2)) * ((T + 1) ^ (2 * (1 - α)) / T)) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
      have h1 := smAM_tendsto_rpow_sub_one_div_self (by linarith : 2 * (1 - α) < 1)
      have hsum := (h0.const_mul (4 / Real.log 2)).add
        (h1.const_mul (4 / (Real.log 2 * (1 - α) ^ 2)))
      simpa using hsum
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      have hTp1 : 0 < T + 1 := by linarith
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      let X : ℝ := (T + 1) ^ (1 - α) / (1 - α)
      have hsq : (1 + X) ^ 2 ≤ 2 + 2 * X ^ 2 := by nlinarith [sq_nonneg (1 - X)]
      have hXsq : X ^ 2 = (T + 1) ^ (2 * (1 - α)) / (1 - α) ^ 2 := by
        dsimp [X]
        rw [div_pow, ← Real.rpow_natCast ((T + 1) ^ (1 - α)) 2, ← Real.rpow_mul hTp1.le]
        congr 2; ring
      dsimp only [rem1]
      calc
        (2 / Real.log 2) * (1 + X) ^ 2 / T
            ≤ (2 / Real.log 2) * (2 + 2 * X ^ 2) / T := by gcongr
        _ = (4 / Real.log 2) * ((1 : ℝ) / T) +
              (4 / (Real.log 2 * (1 - α) ^ 2)) * ((T + 1) ^ (2 * (1 - α)) / T) := by
          rw [hXsq]; field_simp [hlog2.ne', show (1 - α) ≠ 0 by linarith, hT_pos.ne']; ring
  have hlim_rem3 : Tendsto rem3 atTop (𝓝 0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : rem3 = fun T ↦ (Real.log 2 / 2) * rem1 T := by
      ext T; dsimp only [rem3, rem1]; field_simp [hlog2.ne']
    rw [heq]
    simpa using hlim_rem1.const_mul (Real.log 2 / 2)
  have hlim_rem2 : Tendsto rem2 atTop (𝓝 0) := by
    have hdom : Tendsto (fun T : ℝ ↦
        4 * ((1 : ℝ) / T) + (8 / β) * ((T + 1) ^ (β / 2) / T) +
          (4 / (1 - β)) * ((T + 1) ^ (1 - β) / T) +
          (8 / (β * (1 - β))) * ((T + 1) ^ (1 - β / 2) / T)) atTop (𝓝 0) := by
      have h0 := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul 4
      have h1 := (smAM_tendsto_rpow_sub_one_div_self (by linarith : β / 2 < 1)).const_mul (8 / β)
      have h2 := (smAM_tendsto_rpow_sub_one_div_self (by linarith : 1 - β < 1)).const_mul (4 / (1 - β))
      have h3 := (smAM_tendsto_rpow_sub_one_div_self (by linarith : 1 - β / 2 < 1)).const_mul
        (8 / (β * (1 - β)))
      simpa using ((h0.add h1).add h2).add h3
    refine hdom.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hTp1 : 0 < T + 1 := by linarith
    have hpow_mul : (T + 1) ^ (β / 2) * (T + 1) ^ (1 - β) = (T + 1) ^ (1 - β / 2) := by
      rw [← Real.rpow_add hTp1]
      congr 1; ring
    dsimp only [rem2]
    calc
      4 * ((1 : ℝ) / T) + (8 / β) * ((T + 1) ^ (β / 2) / T) +
          (4 / (1 - β)) * ((T + 1) ^ (1 - β) / T) +
          (8 / (β * (1 - β))) * ((T + 1) ^ (1 - β / 2) / T)
          = (4 + (8 / β) * (T + 1) ^ (β / 2) + (4 / (1 - β)) * (T + 1) ^ (1 - β) +
              (8 / (β * (1 - β))) * ((T + 1) ^ (β / 2) * (T + 1) ^ (1 - β))) / T := by
        rw [hpow_mul]; ring
      _ = 4 * (1 + (2 / β) * (T + 1) ^ (β / 2)) * (1 + (T + 1) ^ (1 - β) / (1 - β)) / T := by
        field_simp [show β ≠ 0 by linarith, show 1 - β ≠ 0 by linarith]; ring
  have hpartial_lim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)) atTop (𝓝 S) := by
    refine hsumm_S.hasSum.tendsto_sum_nat.congr fun N ↦ ?_
    refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro b hb; simp only [Finset.mem_Icc] at hb; exact ⟨b - 1, by simp; omega, by omega⟩
    · intro n _; rw [Nat.cast_add, Nat.cast_one]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hpartial_lim) (ε / 2) (by linarith)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp (hlim_rem1.add (hlim_rem2.add hlim_rem3)))
    (ε / 2) (by linarith)
  refine ⟨max (max (N₀ : ℝ) 1) T₁, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hT_N0 : (N₀ : ℝ) ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hT_T1 : T₁ ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  let N : ℕ := Nat.floor T + 1
  have hNT_lt : T < (N : ℝ) := by
    push_cast [N]
    exact Nat.lt_floor_add_one T
  have hN_ge_N0 : N₀ ≤ N := by
    have : (N₀ : ℝ) < (N : ℝ) := lt_of_le_of_lt hT_N0 hNT_lt
    exact_mod_cast this.le
  have hdiff_bd : |(1 / T) * (∫ t in (1 : ℝ)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
        ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)| ≤ rem1 T + (rem2 T + rem3 T) :=
    smAM_dirichletPoly_half_gt_diff_le hσ (by linarith : 0 ≤ α) hα_lt1 hα_le hβ_pos hβ_lt1 hβ_le hT_ge1
  have hrem_bd : rem1 T + (rem2 T + rem3 T) < ε / 2 := by
    have hlt := hT₁ T hT_T1
    rw [Real.dist_eq, add_zero, add_zero, sub_zero, abs_of_nonneg] at hlt
    · exact hlt
    · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hr1 : 0 ≤ rem1 T := by positivity
      have hr2 : 0 ≤ rem2 T := by
        dsimp only [rem2]
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
          (add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith)))) hT_pos.le
      have hr3 : 0 ≤ rem3 T := by positivity
      linarith
  have hdiag_bd : |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ) - S| < ε / 2 := by
    have h := hN₀ N hN_ge_N0
    rw [Real.dist_eq] at h
    exact h
  rw [Real.dist_eq]
  have htri1 : |(1 / T) * (∫ t in (1 : ℝ)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) - S| ≤
      |(1 / T) * (∫ t in (1 : ℝ)..T, ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)| +
        |∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ) - S| :=
    abs_sub_le ((1 / T) * (∫ t in (1 : ℝ)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2))
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * σ)) S
  linarith

theorem tendsto_mean_sq_riemannZeta_Icc_one_of_half_lt {σ : ℝ} (hσ : 1 / 2 < σ) :
    Tendsto (fun T : ℝ ↦ (1 / T) *
        ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 * σ))) := by
  let S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 * σ)
  have hS_nn : 0 ≤ S := tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity) _
  have hc2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨K, hK_pos, happrox⟩ := riemannZeta_approx_dirichletPoly_sub_bound zero_lt_one hc2pi
  have hrem_zero : Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (1 : ℝ)..T,
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) (Nat.floor T + 1) ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 0) := by
    let γ : ℝ := max (2 - 2 * σ) 0
    have hγ_nn : 0 ≤ γ := le_max_right _ _
    have hγ_lt1 : γ < 1 := max_lt (by linarith) zero_lt_one
    have hdom : Tendsto (fun T : ℝ ↦
        2 * ((T + 1) ^ γ / T) + (2 * K ^ 2) * T ^ (-2 * σ)) atTop (𝓝 0) := by
      have h1 := (smAM_tendsto_rpow_sub_one_div_self hγ_lt1).const_mul 2
      have h2 := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * σ)).const_mul (2 * K ^ 2)
      simpa using h1.add h2
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have hT_pos : 0 < T := by linarith
      let N : ℕ := Nat.floor T + 1
      have hN1 : 1 ≤ N := Nat.succ_pos _
      have hNT_lt : T < (N : ℝ) := by
        push_cast [N]
        exact Nat.lt_floor_add_one T
      have hN_le : (N : ℝ) ≤ T + 1 := by
        have := Nat.floor_le (by linarith : 0 ≤ T)
        push_cast [N]
        linarith
      have hN_pow1 : (N : ℝ) ^ (2 - 2 * σ) ≤ (T + 1) ^ γ := by
        calc
          (N : ℝ) ^ (2 - 2 * σ) ≤ (N : ℝ) ^ γ :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (le_max_left _ _)
          _ ≤ (T + 1) ^ γ := Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le hγ_nn
      have hN_pow2 : (N : ℝ) ^ (-2 * σ) ≤ T ^ (-2 * σ) :=
        Real.rpow_le_rpow_of_nonpos hT_pos hNT_lt.le (by linarith)
      have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
          ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
              dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
            2 * (N : ℝ) ^ (2 - 2 * σ) * t ^ (-2 : ℝ) + 2 * K ^ 2 * (N : ℝ) ^ (-2 * σ) := by
        intro t ht
        have ht1 : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
        have htN : |t| ≤ (1 : ℝ) * (N : ℝ) := by
          rw [one_mul, abs_of_nonneg (by linarith [ht.1])]
          exact ht.2.trans hNT_lt.le
        have hbd := happrox hN1 (by linarith : 0 < σ) ht1 htN
        rw [abs_of_nonneg (by linarith [ht.1])] at hbd
        have hsq : ((N : ℝ) ^ (1 - σ) / t + K * (N : ℝ) ^ (-σ)) ^ 2 ≤
            2 * ((N : ℝ) ^ (1 - σ) / t) ^ 2 + 2 * (K * (N : ℝ) ^ (-σ)) ^ 2 := by
          nlinarith [sq_nonneg ((N : ℝ) ^ (1 - σ) / t - K * (N : ℝ) ^ (-σ))]
        have h1 : ((N : ℝ) ^ (1 - σ) / t) ^ 2 = (N : ℝ) ^ (2 - 2 * σ) * t ^ (-2 : ℝ) := by
          rw [div_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 - σ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg N), div_eq_mul_inv,
            ← Real.rpow_natCast t 2, ← Real.rpow_neg (by linarith [ht.1] : 0 ≤ t)]
          congr 2; ring
        have h2 : (K * (N : ℝ) ^ (-σ)) ^ 2 = K ^ 2 * (N : ℝ) ^ (-2 * σ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-σ)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg N)]
          congr 2; ring
        have hsq0 : ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
            ((N : ℝ) ^ (1 - σ) / t + K * (N : ℝ) ^ (-σ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd 2
        linarith [hsq0, hsq, h1, h2]
      have hdiff_int : IntervalIntegrable (fun t : ℝ ↦
          ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
        (((smAM_continuousOn_riemannZeta_Icc (σ := σ) (b := T) le_rfl).sub
          (continuous_dirichletPoly_one N σ).continuousOn).norm.pow 2).intervalIntegrable_of_Icc hT
      have hrhs_int1 : IntervalIntegrable (fun t : ℝ ↦
          2 * (N : ℝ) ^ (2 - 2 * σ) * t ^ (-2 : ℝ)) volume 1 T :=
        (continuousOn_const.mul
          (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))).intervalIntegrable_of_Icc hT
      have hint_mono : ∫ t in (1 : ℝ)..T,
          ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          2 * (N : ℝ) ^ (2 - 2 * σ) * (1 - T ^ (-1 : ℝ)) +
            2 * K ^ 2 * (N : ℝ) ^ (-2 * σ) * (T - 1) := by
        have hle := intervalIntegral.integral_mono_on hT hdiff_int
          (hrhs_int1.add intervalIntegrable_const) hpt
        have hrpow_eval : ∫ t in (1 : ℝ)..T, t ^ (-2 : ℝ) = 1 - T ^ (-1 : ℝ) := by
          rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
            rw [Set.uIcc_of_le hT] at h; linarith [h.1]⟩)]
          simp only [Real.one_rpow, show (-2 : ℝ) + 1 = -1 by norm_num]
          ring
        rw [intervalIntegral.integral_add hrhs_int1 intervalIntegrable_const,
          intervalIntegral.integral_const_mul, hrpow_eval, intervalIntegral.integral_const,
          smul_eq_mul] at hle
        linarith
      have h1mT : 1 - T ^ (-1 : ℝ) ≤ 1 := by
        have hpow_nn : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT_pos.le _
        linarith
      have hTm1 : T - 1 ≤ T := by linarith
      calc
        (1 / T) * ∫ t in (1 : ℝ)..T,
            ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
              dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
            ≤ (1 / T) * (2 * (N : ℝ) ^ (2 - 2 * σ) * 1 +
                2 * K ^ 2 * (N : ℝ) ^ (-2 * σ) * T) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : 2 * (N : ℝ) ^ (2 - 2 * σ) * (1 - T ^ (-1 : ℝ)) ≤ 2 * (N : ℝ) ^ (2 - 2 * σ) * 1 :=
            mul_le_mul_of_nonneg_left h1mT (by positivity)
          have h2 : 2 * K ^ 2 * (N : ℝ) ^ (-2 * σ) * (T - 1) ≤ 2 * K ^ 2 * (N : ℝ) ^ (-2 * σ) * T :=
            mul_le_mul_of_nonneg_left hTm1 (by positivity)
          linarith
        _ ≤ (1 / T) * (2 * (T + 1) ^ γ * 1 + 2 * K ^ 2 * T ^ (-2 * σ) * T) := by
          gcongr
        _ = 2 * ((T + 1) ^ γ / T) + (2 * K ^ 2) * T ^ (-2 * σ) := by
          field_simp [hT_pos.ne']
  have hpoly_lim := smAM_tendsto_mean_sq_dirichletPoly_of_half_lt hσ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (8 * max S 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδS1 : δ * S ≤ ε / 8 := by
    calc
      δ * S ≤ (ε / (8 * max S 1)) * max S 1 :=
        mul_le_mul (min_le_right _ _) (le_max_left _ _) hS_nn (by positivity)
      _ = ε / 8 := by
        have hmax : max S 1 ≠ 0 := by positivity
        field_simp [hmax]
  have hδS2 : (δ / (1 + δ)) * S ≤ ε / 8 := by
    calc
      (δ / (1 + δ)) * S ≤ δ * S :=
        mul_le_mul_of_nonneg_right (div_le_self hδ_pos.le (by linarith)) hS_nn
      _ ≤ ε / 8 := hδS1
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (ε / 4) (by linarith)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hrem_zero)
    (ε / (4 * (1 + δ⁻¹))) (by positivity)
  refine ⟨max (max 1 T₁) T₂, fun T hT ↦ ?_⟩
  have hT_ge1 : 1 ≤ T := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hT)
  have hT_T1 : T₁ ≤ T := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hT)
  have hT_T2 : T₂ ≤ T := le_trans (le_max_right _ _) hT
  have hT_pos : 0 < T := by linarith
  let N : ℕ := Nat.floor T + 1
  let IZ : ℝ := (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
  let ID : ℝ := (1 / T) * ∫ t in (1 : ℝ)..T,
    ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
  let IR : ℝ := (1 / T) * ∫ t in (1 : ℝ)..T,
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
      dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hIZ_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    ((smAM_continuousOn_riemannZeta_Icc (σ := σ) (b := T) le_rfl).norm.pow 2).intervalIntegrable_of_Icc hT_ge1
  have hID_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    ((continuous_dirichletPoly_one N σ).norm.pow 2).continuousOn.intervalIntegrable_of_Icc hT_ge1
  have hIR_int : IntervalIntegrable (fun t : ℝ ↦
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    (((smAM_continuousOn_riemannZeta_Icc (σ := σ) (b := T) le_rfl).sub
      (continuous_dirichletPoly_one N σ).continuousOn).norm.pow 2).intervalIntegrable_of_Icc hT_ge1
  have hyoung : ∀ a b : ℂ,
      ‖a + b‖ ^ 2 ≤ (1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 := by
    intro a b
    have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    have hsq : 0 ≤ δ * ((1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) := by
      have hid : δ * ((1 + δ) * ‖a‖ ^ 2 + (1 + δ⁻¹) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2) =
          (δ * ‖a‖ - ‖b‖) ^ 2 := by
        field_simp [hδ_pos.ne']
        ring
      rw [hid]
      exact sq_nonneg _
    have hle := nonneg_of_mul_nonneg_right hsq hδ_pos
    linarith
  have hupper_pt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (1 + δ) * ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 +
          (1 + δ⁻¹) * ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun t _ ↦ by
    simpa [add_sub_cancel] using hyoung (dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I))
      (riemannZeta ((σ : ℂ) + (t : ℂ) * I) - dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I))
  have hlower_pt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        (1 + δ) * ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 +
          (1 + δ⁻¹) * ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun t _ ↦ by
    have h := hyoung (riemannZeta ((σ : ℂ) + (t : ℂ) * I))
      (-(riemannZeta ((σ : ℂ) + (t : ℂ) * I) - dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)))
    rw [norm_neg] at h
    simpa using h
  have hupper : IZ ≤ (1 + δ) * ID + (1 + δ⁻¹) * IR := by
    have hint := intervalIntegral.integral_mono_on hT_ge1 hIZ_int
      ((hID_int.const_mul (1 + δ)).add (hIR_int.const_mul (1 + δ⁻¹))) hupper_pt
    rw [intervalIntegral.integral_add (hID_int.const_mul _) (hIR_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    calc
      IZ = (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := rfl
      _ ≤ (1 / T) * ((1 + δ) * (∫ t in (1 : ℝ)..T,
            ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (1 + δ⁻¹) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (1 + δ) * ID + (1 + δ⁻¹) * IR := by dsimp only [ID, IR]; ring
  have hlower : ID ≤ (1 + δ) * IZ + (1 + δ⁻¹) * IR := by
    have hint := intervalIntegral.integral_mono_on hT_ge1 hID_int
      ((hIZ_int.const_mul (1 + δ)).add (hIR_int.const_mul (1 + δ⁻¹))) hlower_pt
    rw [intervalIntegral.integral_add (hIZ_int.const_mul _) (hIR_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
    calc
      ID = (1 / T) * ∫ t in (1 : ℝ)..T,
            ‖dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := rfl
      _ ≤ (1 / T) * ((1 + δ) * (∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (1 + δ⁻¹) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = (1 + δ) * IZ + (1 + δ⁻¹) * IR := by dsimp only [IZ, IR]; ring
  have hID_bd : |ID - S| < ε / 4 := by
    have h := hT₁ T hT_T1
    rw [Real.dist_eq] at h
    exact h
  have hIR_nn : 0 ≤ IR :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT_ge1 fun _ _ ↦ sq_nonneg _)
  have hIR_bd : (1 + δ⁻¹) * IR < ε / 4 := by
    have hlt := hT₂ T hT_T2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hIR_nn] at hlt
    have hpos : 0 < 1 + δ⁻¹ := by positivity
    calc
      (1 + δ⁻¹) * IR < (1 + δ⁻¹) * (ε / (4 * (1 + δ⁻¹))) :=
        mul_lt_mul_of_pos_left hlt hpos
      _ = ε / 4 := by field_simp [hpos.ne']
  have hupper_S : IZ - S < ε := by
    have hID_le : ID - S ≤ ε / 4 := by linarith [(abs_lt.mp hID_bd).2]
    have hmul : (1 + δ) * (ID - S) ≤ (1 + δ) * (ε / 4) := by gcongr
    have h32 : (1 + δ) * (ε / 4) ≤ (3 / 2 : ℝ) * (ε / 4) := by gcongr; linarith
    calc
      IZ - S ≤ (1 + δ) * ID + (1 + δ⁻¹) * IR - S := by linarith
      _ = (1 + δ) * (ID - S) + δ * S + (1 + δ⁻¹) * IR := by ring
      _ ≤ (3 / 2 : ℝ) * (ε / 4) + ε / 8 + ε / 4 := by linarith
      _ < ε := by linarith
  have hlower_S : S - IZ < ε := by
    have h1pδ_pos : 0 < 1 + δ := by linarith
    have hlow' : ID - (1 + δ⁻¹) * IR ≤ (1 + δ) * IZ := by linarith
    have hdiv : (ID - (1 + δ⁻¹) * IR) / (1 + δ) ≤ IZ :=
      (div_le_iff₀ h1pδ_pos).mpr (by linarith)
    have hS_sub : S - ID ≤ ε / 4 := by linarith [(abs_lt.mp hID_bd).1]
    have hdiv1 : (S - ID) / (1 + δ) ≤ ε / 4 := by
      calc
        (S - ID) / (1 + δ) ≤ (ε / 4) / (1 + δ) := div_le_div_of_nonneg_right hS_sub h1pδ_pos.le
        _ ≤ (ε / 4) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
        _ = ε / 4 := div_one _
    have hdiv2 : ((1 + δ⁻¹) * IR) / (1 + δ) ≤ ε / 4 := by
      calc
        ((1 + δ⁻¹) * IR) / (1 + δ) ≤ (ε / 4) / (1 + δ) :=
          div_le_div_of_nonneg_right hIR_bd.le h1pδ_pos.le
        _ ≤ (ε / 4) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one (by linarith)
        _ = ε / 4 := div_one _
    calc
      S - IZ ≤ S - (ID - (1 + δ⁻¹) * IR) / (1 + δ) := by linarith
      _ = (δ / (1 + δ)) * S + (S - ID) / (1 + δ) + ((1 + δ⁻¹) * IR) / (1 + δ) := by
        field_simp [h1pδ_pos.ne']; ring
      _ ≤ ε / 8 + ε / 4 + ε / 4 := by linarith
      _ < ε := by linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, hupper_S⟩

theorem tendsto_mean_sq_riemannZeta_of_half_lt {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≠ 1) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * T)) *
        ∫ t in (-T)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
      atTop (𝓝 (∑' n : ℕ, (n : ℝ) ^ (-2 * σ))) := by
  have htsum_eq : ∑' n : ℕ, (n : ℝ) ^ (-2 * σ) = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 * σ) := by
    have hsumm : Summable fun n : ℕ ↦ (n : ℝ) ^ (-2 * σ) := by
      have h := Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2 * σ)
      refine h.congr fun n ↦ ?_
      rw [one_div, ← Real.rpow_neg (Nat.cast_nonneg n), neg_mul]
    rw [Summable.tsum_eq_zero_add hsumm, Nat.cast_zero,
      Real.zero_rpow (by linarith : -2 * σ ≠ 0), zero_add]
    refine tsum_congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  rw [htsum_eq]
  have hcont : Continuous fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    have hlin : Continuous fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hcz : Continuous fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hne1 : ((σ : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp at hre
        exact hσ1 hre
      have hz : ContinuousAt riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
        (differentiableAt_riemannZeta hne1).continuousAt
      exact hz.comp_of_eq (hlin.continuousAt (x := t)) rfl
    exact Continuous.pow hcz.norm 2
  have heven : ∀ t : ℝ,
      ‖riemannZeta ((σ : ℂ) + (-t : ℂ) * I)‖ ^ 2 =
        ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun t ↦ by
    have hconj_arg : (σ : ℂ) + (-t : ℂ) * I = conj ((σ : ℂ) + (t : ℂ) * I) := by
      simp
    rw [hconj_arg, riemannZeta_conj, Complex.norm_conj]
  have hbase := tendsto_mean_sq_riemannZeta_Icc_one_of_half_lt hσ
  have hconst_zero : Tendsto (fun T : ℝ ↦
      (1 / T) * ∫ t in (0 : ℝ)..1, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦
        (1 / T) * ∫ t in (0 : ℝ)..1, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
        atTop (𝓝 (0 * ∫ t in (0 : ℝ)..1, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).mul_const _
    rw [zero_mul] at h1
    exact h1
  have hsum := hconst_zero.add hbase
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
  have hT_pos : 0 < T := by linarith
  have hsplit_symm := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-T) 0)
    (hcont.intervalIntegrable (μ := volume) 0 T)
  have href : ∫ t in (-T)..0, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    calc
      ∫ t in (-T)..0, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
          = ∫ t in (-T)..(-0), ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [neg_zero]
      _ = ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 :=
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
          (f := fun t : ℝ ↦ ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)).symm
      _ = ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by simpa only [Complex.ofReal_neg] using heven t
  have hsplit_0T := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (hcont.intervalIntegrable (μ := volume) 1 T)
  have halg : ∀ a b : ℝ, (1 / T) * a + (1 / T) * b = (1 / (2 * T)) * (2 * (a + b)) := by
    intro a b; field_simp [hT_pos.ne']
  have hadd_eq :
      (∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        2 * ∫ t in (0 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    (two_mul _).symm
  rw [← hsplit_symm, href, hadd_eq, ← hsplit_0T]
  exact halg
    (∫ t in (0 : ℝ)..1, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)
    (∫ t in (1 : ℝ)..T, ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2)

lemma smAM_poly_half_Icc_mean_sq_bound {T : ℝ} (hT : 1 ≤ T) :
    (1 / T) * ∫ t in (1 : ℝ)..T,
        ‖dirichletPoly (fun _ ↦ 1) (Nat.floor T + 1) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (2 + 36 / Real.log 2 + 16) * Real.log (T + 2) := by
  have hhalf_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hcont_poly : ∀ N : ℕ, Continuous fun t : ℝ ↦
      ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun N ↦ by
    have hc : Continuous fun t : ℝ ↦
        ‖dirichletPoly (fun _ ↦ 1) N (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
      (continuous_dirichletPoly_one N (1 / 2)).norm.pow 2
    simpa only [hhalf_eq] using hc
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT_pos : 0 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log (T + 2) :=
    hlog3.le.trans (Real.log_le_log (by norm_num) (by linarith))
  let N : ℕ := Nat.floor T + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hN_le : (N : ℝ) ≤ T + 1 := by
    have := Nat.floor_le (by linarith : 0 ≤ T)
    push_cast [N]
    linarith
  have hN_le_2T : (N : ℝ) ≤ 2 * T := by linarith
  have hlogN_le : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (T + 2) := by
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (T + 2) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsum_half : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      3 * Real.sqrt (T + 1) := by
    have hbd := smAM_sum_Icc_one_rpow_neg_le (α := 1 / 2) (by norm_num) (by norm_num) N hN1
    have hr1 : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hr1] at hbd
    have hsqrt_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (T + 1) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt hN_le
    have hsqrt_ge1 : 1 ≤ Real.sqrt (T + 1) := Real.one_le_sqrt.mpr (by linarith)
    linarith
  have hharm_bd : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) ≤ 2 * Real.log (T + 2) := by
    have heq : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) =
        ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one, one_div]
    rw [heq]
    exact (smAM_harmonic_Icc_one_le hN1).trans hlogN_le
  have hoff := offDiag_dirichlet_sum_bound_of_ge_half (σ := 1 / 2) le_rfl N hN1
  have hpoly_symm :
      ‖(∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * (1 / 2 : ℝ))‖ ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          if m = n then 0 else
            2 * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) / |Real.log n - Real.log m| := by
    have h := integral_norm_sq_dirichletPoly_sub_diag_le (fun _ ↦ 1) N (1 / 2) T
    simp only [norm_one, one_pow, one_mul, mul_one, hhalf_eq] at h
    exact h
  have h_even_poly : ∫ t in (-T)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      2 * ∫ t in (0 : ℝ)..T,
        ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    simpa only [hhalf_eq] using smAM_dirichletPoly_even_integral N (1 / 2) (T := T)
  have hint_01_nn : 0 ≤ ∫ t in (0 : ℝ)..1,
      ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hsplit_0T := intervalIntegral.integral_add_adjacent_intervals
    ((hcont_poly N).intervalIntegrable (μ := volume) 0 1)
    ((hcont_poly N).intervalIntegrable (μ := volume) 1 T)
  have hIcc_le : 2 * ∫ t in (1 : ℝ)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      ∫ t in (-T)..T, ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    rw [h_even_poly, ← hsplit_0T]
    linarith
  have hdiag_le : ∫ t in (-T)..T,
      ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      2 * T * (2 * Real.log (T + 2)) +
        ((4 / Real.log 2) * (9 * (T + 1)) + 8 * (2 * Real.log (T + 2)) * (N : ℝ)) := by
    have habs := (Real.norm_eq_abs _).le.trans hpoly_symm
    have hsub_le : (∫ t in (-T)..T,
        ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) -
          2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) ≤
        (4 / Real.log 2) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 +
          8 * (1 + Real.log N) * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) :=
      (le_abs_self _).trans (habs.trans hoff)
    have hsum_sq : (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤ 9 * (T + 1) := by
      have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      calc
        (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2
            ≤ (3 * Real.sqrt (T + 1)) ^ 2 := pow_le_pow_left₀ hnn hsum_half 2
        _ = 9 * (Real.sqrt (T + 1)) ^ 2 := by ring
        _ = 9 * (T + 1) := by rw [Real.sq_sqrt (by linarith)]
    have hsum_zero : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) = N := by
      simp [Nat.card_Icc]
    rw [hsum_zero] at hsub_le
    have h1 : 2 * T * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-2 * (1 / 2 : ℝ)) ≤
        2 * T * (2 * Real.log (T + 2)) := by gcongr
    have h2 : (4 / Real.log 2) * (∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 ≤
        (4 / Real.log 2) * (9 * (T + 1)) := by gcongr
    have h3 : 8 * (1 + Real.log (N : ℝ)) * (N : ℝ) ≤ 8 * (2 * Real.log (T + 2)) * (N : ℝ) := by
      gcongr
    linarith
  have hT1_le : 9 * (T + 1) ≤ 18 * T := by linarith
  have h2_le : (4 / Real.log 2) * (9 * (T + 1)) ≤ (4 / Real.log 2) * (18 * T) :=
    mul_le_mul_of_nonneg_left hT1_le (by positivity)
  have hN_le' : 8 * (2 * Real.log (T + 2)) * (N : ℝ) ≤ 8 * (2 * Real.log (T + 2)) * (2 * T) :=
    mul_le_mul_of_nonneg_left hN_le_2T (by positivity)
  have h2T_pos : 0 < 2 * T := by linarith
  have halg1 : ∀ X : ℝ, (1 / T) * X = (2 * X) / (2 * T) := fun X ↦ by
    field_simp [hT_pos.ne']
  calc
    (1 / T) * ∫ t in (1 : ℝ)..T,
        ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        = (2 * ∫ t in (1 : ℝ)..T,
            ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) / (2 * T) :=
      halg1 _
    _ ≤ (2 * T * (2 * Real.log (T + 2)) +
          ((4 / Real.log 2) * (18 * T) + 8 * (2 * Real.log (T + 2)) * (2 * T))) / (2 * T) := by
      refine div_le_div_of_nonneg_right (by linarith [hIcc_le, hdiag_le, h2_le, hN_le']) h2T_pos.le
    _ = 2 * Real.log (T + 2) + (36 / Real.log 2) * 1 + 16 * Real.log (T + 2) := by
      have hfac : (2 * T * (2 * Real.log (T + 2)) +
            ((4 / Real.log 2) * (18 * T) + 8 * (2 * Real.log (T + 2)) * (2 * T))) =
          (2 * Real.log (T + 2) + (36 / Real.log 2) * 1 + 16 * Real.log (T + 2)) * (2 * T) := by
        ring
      rw [hfac, mul_div_cancel_right₀ _ h2T_pos.ne']
    _ ≤ 2 * Real.log (T + 2) + (36 / Real.log 2) * Real.log (T + 2) + 16 * Real.log (T + 2) := by
      have h36 : (36 / Real.log 2) * 1 ≤ (36 / Real.log 2) * Real.log (T + 2) :=
        mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
      linarith
    _ = (2 + 36 / Real.log 2 + 16) * Real.log (T + 2) := by ring

lemma smAM_zeta_sub_poly_half_Icc_mean_sq_bound {K : ℝ} (hK_pos : 0 < K)
    (happrox : ∀ ⦃N : ℕ⦄, 1 ≤ N → ∀ ⦃σ t : ℝ⦄, 0 < σ → 1 ≤ |t| → |t| ≤ (1 : ℝ) * (N : ℝ) →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I) - dirichletPoly (fun _ ↦ 1) N ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (N : ℝ) ^ (1 - σ) / |t| + K * (N : ℝ) ^ (-σ))
    {T : ℝ} (hT : 1 ≤ T) :
    (1 / T) * ∫ t in (1 : ℝ)..T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
          dirichletPoly (fun _ ↦ 1) (Nat.floor T + 1) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      4 + 2 * K ^ 2 := by
  have hhalf_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hT_pos : 0 < T := by linarith
  let N : ℕ := Nat.floor T + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hNT_lt : T < (N : ℝ) := by
    push_cast [N]
    exact Nat.lt_floor_add_one T
  have hN_le : (N : ℝ) ≤ T + 1 := by
    have := Nat.floor_le (by linarith : 0 ≤ T)
    push_cast [N]
    linarith
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
          dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        2 * (T + 1) * t ^ (-2 : ℝ) + 2 * K ^ 2 := by
    intro t ht
    have ht1 : 1 ≤ |t| := by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1
    have htN : |t| ≤ (1 : ℝ) * (N : ℝ) := by
      rw [one_mul, abs_of_nonneg (by linarith [ht.1])]
      exact ht.2.trans hNT_lt.le
    have hbd := happrox (N := N) hN1 (σ := 1 / 2) (t := t) (by norm_num) ht1 htN
    rw [abs_of_nonneg (by linarith [ht.1]), hhalf_eq] at hbd
    have hNhalf : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN1) (by norm_num)
    have hNpow1 : ((N : ℝ) ^ (1 - (1 / 2 : ℝ))) ^ 2 = (N : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 - (1 / 2 : ℝ))) 2,
        ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    have hbd' : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        (N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K := by
      calc
        _ ≤ (N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K * (N : ℝ) ^ (-(1 / 2 : ℝ)) := hbd
        _ ≤ (N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K * 1 := by gcongr
        _ = (N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K := by ring
    have hsq : ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K) ^ 2 ≤
        2 * ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t) ^ 2 + 2 * K ^ 2 := by
      nlinarith [sq_nonneg ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t - K)]
    have h1 : ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t) ^ 2 = (N : ℝ) * t ^ (-2 : ℝ) := by
      rw [div_pow, hNpow1, div_eq_mul_inv, ← Real.rpow_natCast t 2,
        ← Real.rpow_neg (by linarith [ht.1] : 0 ≤ t)]
      simp only [Nat.cast_ofNat]
    have h2 : (N : ℝ) * t ^ (-2 : ℝ) ≤ (T + 1) * t ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right hN_le (Real.rpow_nonneg (by linarith [ht.1]) _)
    have hsq0 : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        ((N : ℝ) ^ (1 - (1 / 2 : ℝ)) / t + K) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbd' 2
    linarith [hsq0, hsq, h1, h2]
  have hdiff_int : IntervalIntegrable (fun t : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T := by
    have hcp : ContinuousOn (fun t : ℝ ↦
        dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)) (Set.Icc 1 T) := by
      simpa only [hhalf_eq] using (continuous_dirichletPoly_one N (1 / 2)).continuousOn
    exact ((continuous_riemannZeta_half.continuousOn.sub hcp).norm.pow 2).intervalIntegrable_of_Icc hT
  have hrhs_int1 : IntervalIntegrable (fun t : ℝ ↦ 2 * (T + 1) * t ^ (-2 : ℝ)) volume 1 T :=
    (continuousOn_const.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (by dsimp; linarith [ht.1]))).intervalIntegrable_of_Icc hT
  have hint_mono := intervalIntegral.integral_mono_on hT hdiff_int
    (hrhs_int1.add intervalIntegrable_const) hpt
  have hrpow_eval : ∫ t in (1 : ℝ)..T, t ^ (-2 : ℝ) = 1 - T ^ (-1 : ℝ) := by
    rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
      rw [Set.uIcc_of_le hT] at h; linarith [h.1]⟩)]
    simp only [Real.one_rpow, show (-2 : ℝ) + 1 = -1 by norm_num]
    ring
  rw [intervalIntegral.integral_add hrhs_int1 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hrpow_eval, intervalIntegral.integral_const,
    smul_eq_mul] at hint_mono
  have h1mT : 1 - T ^ (-1 : ℝ) ≤ 1 := by
    have hpow_nn : 0 ≤ T ^ (-1 : ℝ) := Real.rpow_nonneg hT_pos.le _
    linarith
  calc
    (1 / T) * ∫ t in (1 : ℝ)..T,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
          dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ (1 / T) * (2 * (T + 1) * 1 + 2 * K ^ 2 * T) := by
      have hle1 : 2 * (T + 1) * (1 - T ^ (-1 : ℝ)) ≤ 2 * (T + 1) * 1 :=
        mul_le_mul_of_nonneg_left h1mT (by positivity)
      have hle2 : (T - 1) * (2 * K ^ 2) ≤ T * (2 * K ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * ((T + 1) / T) + 2 * K ^ 2 := by field_simp [hT_pos.ne']
    _ ≤ 2 * 2 + 2 * K ^ 2 := by
      have hdiv2 : (T + 1) / T ≤ 2 := (div_le_iff₀ hT_pos).mpr (by linarith)
      linarith
    _ = 4 + 2 * K ^ 2 := by norm_num

theorem mean_sq_zeta_sub_long_dirichletPoly_half :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T : ℝ}, 1 ≤ T →
      (∫ t in (1:ℝ)..T, ‖riemannZeta ((1/2:ℂ)+t*I) -
        dirichletPoly (fun _ => 1) (⌊T⌋₊+1) ((1/2:ℂ)+t*I)‖^2) / T ≤ C := by
  obtain ⟨K,hK,H⟩ := riemannZeta_approx_dirichletPoly_sub_bound zero_lt_one
    (by linarith [Real.two_le_pi] : (1:ℝ) < 2*Real.pi)
  refine ⟨4+2*K^2,by positivity,fun {T} hT => ?_⟩
  simpa only [one_div,div_eq_inv_mul,mul_one] using smAM_zeta_sub_poly_half_Icc_mean_sq_bound hK H hT

theorem mean_sq_riemannZeta_half_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * Real.log (T + 2) := by
  have hc2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  obtain ⟨K, hK_pos, happrox⟩ := riemannZeta_approx_dirichletPoly_sub_bound zero_lt_one hc2pi
  have hhalf_eq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 * (2 + 36 / Real.log 2 + 16 + (4 + 2 * K ^ 2))
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log (T + 2) :=
    hlog3.le.trans (Real.log_le_log (by norm_num) (by linarith))
  let N : ℕ := Nat.floor T + 1
  have hpoly_Icc := smAM_poly_half_Icc_mean_sq_bound hT
  have hrem_Icc := smAM_zeta_sub_poly_half_Icc_mean_sq_bound hK_pos happrox hT
  have hzeta_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    (Continuous.pow continuous_riemannZeta_half.norm 2).intervalIntegrable 1 T
  have hcp : Continuous fun t : ℝ ↦
      dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    simpa only [hhalf_eq] using continuous_dirichletPoly_one N (1 / 2)
  have hD_int : IntervalIntegrable
      (fun t : ℝ ↦ ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    (Continuous.pow hcp.norm 2).intervalIntegrable 1 T
  have hR_int : IntervalIntegrable (fun t : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
        dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) volume 1 T :=
    (Continuous.pow (continuous_riemannZeta_half.sub hcp).norm 2).intervalIntegrable 1 T
  have hpt_z : ∀ t ∈ Set.Icc (1 : ℝ) T,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        2 * ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
          2 * ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
            dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun t _ ↦ by
    let d := dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)
    let r := riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - d
    have htri : ‖d + r‖ ≤ ‖d‖ + ‖r‖ := norm_add_le d r
    have hpow : ‖d + r‖ ^ 2 ≤ (‖d‖ + ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq : ‖d + r‖ ^ 2 ≤ 2 * ‖d‖ ^ 2 + 2 * ‖r‖ ^ 2 := by nlinarith [sq_nonneg (‖d‖ - ‖r‖)]
    have hsum : d + r = riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by dsimp [r]; ring
    rwa [hsum] at hsq
  have hint_z := intervalIntegral.integral_mono_on hT hzeta_int
    ((hD_int.const_mul 2).add (hR_int.const_mul 2)) hpt_z
  rw [intervalIntegral.integral_add (hD_int.const_mul 2) (hR_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_z
  calc
    (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ 2 * ((1 / T) * ∫ t in (1 : ℝ)..T,
            ‖dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          2 * ((1 / T) * ∫ t in (1 : ℝ)..T,
            ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
              dirichletPoly (fun _ ↦ 1) N ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hint_z (by positivity : 0 ≤ 1 / T)
      linarith
    _ ≤ 2 * ((2 + 36 / Real.log 2 + 16) * Real.log (T + 2)) + 2 * (4 + 2 * K ^ 2) := by
      gcongr
    _ ≤ 2 * ((2 + 36 / Real.log 2 + 16) * Real.log (T + 2)) +
          2 * ((4 + 2 * K ^ 2) * Real.log (T + 2)) := by
      have h4k : 4 + 2 * K ^ 2 ≤ (4 + 2 * K ^ 2) * Real.log (T + 2) :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      linarith
    _ ≤ C * Real.log (T + 2) := by
      dsimp only [C]
      linarith [hlog_ge1]

theorem mean_sq_riemannZeta_half_symm_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / (2 * T)) * ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * Real.log (T + 2) := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := mean_sq_riemannZeta_half_upper_bound
  have hcont : Continuous fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
    Continuous.pow continuous_riemannZeta_half.norm 2
  let A : ℝ := ∫ t in (0 : ℝ)..1, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  let B : ℝ := max A 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hlog3 : 1 < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  refine ⟨B + C₀, by positivity, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by linarith
  have hlog_ge1 : 1 ≤ Real.log (T + 2) :=
    hlog3.le.trans (Real.log_le_log (by norm_num) (by linarith))
  have heven : ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (-t : ℂ) * I)‖ ^ 2 =
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := fun t ↦ by
    have hconj_arg : (1 / 2 : ℂ) + (-t : ℂ) * I = conj ((1 / 2 : ℂ) + (t : ℂ) * I) := by
      rw [Complex.ext_iff]; simp
    rw [hconj_arg, riemannZeta_conj, Complex.norm_conj]
  have hsplit_symm := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-T) 0)
    (hcont.intervalIntegrable (μ := volume) 0 T)
  have href : ∫ t in (-T)..0, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
    calc
      ∫ t in (-T)..0, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
          = ∫ t in (-T)..(-0), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
        rw [neg_zero]
      _ = ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)‖ ^ 2 :=
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T)
          (f := fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)).symm
      _ = ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by simpa only [Complex.ofReal_neg] using heven t
  have hsplit_0T := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1)
    (hcont.intervalIntegrable (μ := volume) 1 T)
  let I1T : ℝ := ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  let IT : ℝ := ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hIT_eq : IT = 2 * (A + I1T) := by
    dsimp only [IT, A, I1T]
    rw [← hsplit_symm, href, two_mul, ← hsplit_0T]
  have heq : (1 / (2 * T)) * IT = A / T + (1 / T) * I1T := by
    rw [hIT_eq]
    field_simp [hT_pos.ne']
  change (1 / (2 * T)) * IT ≤ (B + C₀) * Real.log (T + 2)
  rw [heq]
  have h01_le : A / T ≤ B := by
    calc
      A / T ≤ B / T := div_le_div_of_nonneg_right (le_max_left A 0) hT_pos.le
      _ ≤ B / 1 := div_le_div_of_nonneg_left hB_nn zero_lt_one hT
      _ = B := div_one B
  calc
    A / T + (1 / T) * I1T ≤ B + C₀ * Real.log (T + 2) := add_le_add h01_le (hbd hT)
    _ ≤ B * Real.log (T + 2) + C₀ * Real.log (T + 2) := by
      have hB_mul : B ≤ B * Real.log (T + 2) := le_mul_of_one_le_right hB_nn hlog_ge1
      linarith
    _ = (B + C₀) * Real.log (T + 2) := by ring

theorem mean_sq_riemannZeta_half_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * T ^ ε := by
  obtain ⟨C₀, hC₀_pos, hbd⟩ := mean_sq_riemannZeta_half_upper_bound
  let C : ℝ := C₀ * (Real.log 3 + 1 / ε)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C, by positivity, fun T hT ↦ ?_⟩
  have hT3 : T + 2 ≤ 3 * T := by linarith
  have hlog_le : Real.log (T + 2) ≤ Real.log 3 + Real.log T := by
    calc
      Real.log (T + 2) ≤ Real.log (3 * T) := Real.log_le_log (by linarith) hT3
      _ = Real.log 3 + Real.log T := Real.log_mul (by norm_num) (by linarith)
  have hpow_ge1 : 1 ≤ T ^ ε := Real.one_le_rpow hT hε.le
  have hlogT : Real.log T ≤ (1 / ε) * T ^ ε := smAM_log_le_inv_eps_rpow hε hT
  calc
    (1 / T) * ∫ t in (1 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
        ≤ C₀ * Real.log (T + 2) := hbd hT
    _ ≤ C₀ * (Real.log 3 * T ^ ε + (1 / ε) * T ^ ε) := by
      gcongr
      have hlog3_mul : Real.log 3 ≤ Real.log 3 * T ^ ε := le_mul_of_one_le_right hlog3_pos.le hpow_ge1
      linarith
    _ = C * T ^ ε := by dsimp only [C]; ring

theorem hardyZ_abs_eq (t : ℝ) :
    |hardyZ t| = ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ :=
  abs_hardyZ t

theorem hardyZ_sq_eq (t : ℝ) :
    (hardyZ t) ^ 2 = ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 := by
  rw [← sq_abs (hardyZ t), hardyZ_abs_eq]

theorem mean_sq_hardyZ_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / T) * ∫ t in (1 : ℝ)..T, (hardyZ t) ^ 2 ≤ C * Real.log (T + 2) := by
  obtain ⟨C, hC_pos, hbd⟩ := mean_sq_riemannZeta_half_upper_bound
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  simpa only [hardyZ_sq_eq] using hbd hT

theorem mean_sq_hardyZ_symm_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / (2 * T)) * ∫ t in (-T)..T, (hardyZ t) ^ 2 ≤ C * Real.log (T + 2) := by
  obtain ⟨C, hC_pos, hbd⟩ := mean_sq_riemannZeta_half_symm_upper_bound
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  simpa only [hardyZ_sq_eq] using hbd hT

theorem mean_sq_hardyZ_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃T : ℝ⦄, 1 ≤ T →
      (1 / T) * ∫ t in (1 : ℝ)..T, (hardyZ t) ^ 2 ≤ C * T ^ ε := by
  obtain ⟨C, hC_pos, hbd⟩ := mean_sq_riemannZeta_half_rpow_bound hε
  refine ⟨C, hC_pos, fun T hT ↦ ?_⟩
  simpa only [hardyZ_sq_eq] using hbd hT

end MeanSquareCriticalHalfPlane

end AnalyticNumberTheory.RiemannZeta
