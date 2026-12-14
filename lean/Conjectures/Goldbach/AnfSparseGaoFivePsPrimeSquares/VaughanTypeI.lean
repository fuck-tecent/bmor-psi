import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.WeylVaughan
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VanDerCorput3

open Finset Filter
open scoped BigOperators ComplexConjugate

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Elementary Harmonic, Log, and Increment Helpers -/

private lemma abs_moebius_le_one_aux (d : ℕ) : |ArithmeticFunction.moebius d| ≤ 1 := by
  by_cases hsq : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
  · simp [ArithmeticFunction.moebius, hsq]

private lemma sum_Icc_inv_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Icc 1 M, ((m : ℝ)⁻¹) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp [mem_Icc]
    rw [hsplit, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast (show 0 < k + 1 by omega)
    have hstep : (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (x := ((k + 1 : ℕ) : ℝ) / (k : ℝ)) (by positivity)
      have hdiv : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (((k + 1 : ℕ) : ℝ)⁻¹) := by
        rw [inv_div]
        push_cast
        field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
        ring
      rw [hdiv, Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
      exact h1
    linarith

lemma log_plus_one_le_rpow_eps {ε : ℝ} (hε : 0 < ε) {X : ℕ} (hX : 1 ≤ X) :
    Real.log (X : ℝ) + 1 ≤ (1 / ε + 1) * (X : ℝ) ^ ε := by
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have h1 : ε * Real.log (X : ℝ) = Real.log ((X : ℝ) ^ ε) := (Real.log_rpow hX_pos ε).symm
  have h2 : Real.log ((X : ℝ) ^ ε) ≤ (X : ℝ) ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos ε)
  have hlog : Real.log (X : ℝ) ≤ (1 / ε) * (X : ℝ) ^ ε := by
    have hle : Real.log (X : ℝ) ≤ (X : ℝ) ^ ε / ε := (le_div_iff₀' hε).mpr (by linarith)
    exact hle.trans_eq (by ring)
  have h1le : (1 : ℝ) ≤ (X : ℝ) ^ ε := Real.one_le_rpow hX_ge1 hε.le
  nlinarith

private lemma abel_log_Ioc_bound {a b : ℕ} (hab : a ≤ b) (hb : 1 ≤ b) (f : ℕ → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ r ∈ Ioc a b, ‖∑ k ∈ Ioc a r, f k‖ ≤ M) :
    ‖∑ k ∈ Ioc a b, (Real.log (k : ℝ) : ℂ) * f k‖ ≤ 2 * Real.log (b : ℝ) * M := by
  have hlogb_nn : 0 ≤ Real.log (b : ℝ) := Real.log_natCast_nonneg b
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [Ioc_eq_empty_of_le le_rfl, sum_empty, norm_zero]
    positivity
  · let pref : ℕ → ℂ := fun r => ∑ k ∈ Ioc a r, f k
    let g : ℕ → ℂ := fun k => if a < k then f k else 0
    have hpg : ∀ r : ℕ, ∑ k ∈ range (r + 1), g k = pref r := by
      intro r
      dsimp only [g, pref]
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [mem_filter, mem_range, mem_Ioc]; omega
    have hpa : pref a = 0 := by simp [pref]
    have hparts : ∑ k ∈ Ioc a b, (Real.log (k : ℝ) : ℂ) * f k =
        (Real.log (b : ℝ) : ℂ) * pref b -
        ∑ k ∈ Ioc a (b - 1),
          ((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) - (Real.log (k : ℝ) : ℂ)) * pref k := by
      calc ∑ k ∈ Ioc a b, (Real.log (k : ℝ) : ℂ) * f k
          = ∑ k ∈ Ioc a b, (Real.log (k : ℝ) : ℂ) * g k :=
            Finset.sum_congr rfl fun k hk => by simp [g, (mem_Ioc.mp hk).1]
        _ = _ := by
            simpa only [hpg, hpa, smul_eq_mul, mul_zero, sub_zero] using
              Finset.sum_Ioc_by_parts (fun k : ℕ => (Real.log (k : ℝ) : ℂ)) g hlt
    rw [hparts]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(Real.log (b : ℝ) : ℂ) * pref b‖ ≤ Real.log (b : ℝ) * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogb_nn]
      exact mul_le_mul_of_nonneg_left (hf b (mem_Ioc.mpr ⟨hlt, le_rfl⟩)) hlogb_nn
    have h2 : ‖∑ k ∈ Ioc a (b - 1),
        ((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) - (Real.log (k : ℝ) : ℂ)) * pref k‖ ≤
        Real.log (b : ℝ) * M := by
      have htele : ∑ k ∈ Ioc a (b - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
          Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) := by
        have heq : Ioc a (b - 1) = Ico (a + 1) b := by
          ext k; simp only [mem_Ioc, mem_Ico]; omega
        rw [heq]
        exact Finset.sum_Ico_sub (fun k : ℕ => Real.log (k : ℝ)) (show a + 1 ≤ b by omega)
      calc _ ≤ ∑ k ∈ Ioc a (b - 1),
              ‖((Real.log ((k + 1 : ℕ) : ℝ) : ℂ) - (Real.log (k : ℝ) : ℂ)) * pref k‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ Ioc a (b - 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * M := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_mem := mem_Ioc.mp hk
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
            have hdiff_nn : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
              sub_nonneg.mpr (Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k))
            rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left
              (hf k (mem_Ioc.mpr ⟨hk_mem.1, by omega⟩)) hdiff_nn
        _ = (Real.log (b : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) * M := by
            rw [← Finset.sum_mul, htele]
        _ ≤ Real.log (b : ℝ) * M := by
            have hloga1 : 0 ≤ Real.log ((a + 1 : ℕ) : ℝ) := Real.log_natCast_nonneg (a + 1)
            nlinarith
    linarith

lemma rpow_sub_rpow_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {L₁ L₂ l₁ l₂ : ℕ} (hL1 : 1 ≤ L₁) (hl1 : L₁ ≤ l₂) (hlt : l₂ < l₁) (hl2 : l₁ ≤ L₂) :
    γ * ((l₁ - l₂ : ℕ) : ℝ) * (L₂ : ℝ) ^ (γ - 1) ≤ (l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ ∧
      (l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ ≤ γ * ((l₁ - l₂ : ℕ) : ℝ) * (L₁ : ℝ) ^ (γ - 1) := by
  have htele : ∑ j ∈ Ico l₂ l₁, (((j + 1 : ℕ) : ℝ) ^ γ - (j : ℝ) ^ γ) =
      (l₁ : ℝ) ^ γ - (l₂ : ℝ) ^ γ :=
    Finset.sum_Ico_sub (fun j : ℕ => (j : ℝ) ^ γ) hlt.le
  have hcard : ((Ico l₂ l₁).card : ℝ) = ((l₁ - l₂ : ℕ) : ℝ) := by rw [Nat.card_Ico]
  have hγ_le0 : γ - 1 ≤ 0 := by linarith
  have hL1_pos : (0 : ℝ) < L₁ := by exact_mod_cast (show 0 < L₁ by omega)
  constructor
  · rw [← htele]
    calc γ * ((l₁ - l₂ : ℕ) : ℝ) * (L₂ : ℝ) ^ (γ - 1)
        = ∑ _j ∈ Ico l₂ l₁, (γ * (L₂ : ℝ) ^ (γ - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ ∑ j ∈ Ico l₂ l₁, (((j + 1 : ℕ) : ℝ) ^ γ - (j : ℝ) ^ γ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_mem := mem_Ico.mp hj
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
          have hlo := (rpow_increment_bounds hγ0 hγ1 hj_pos).1
          have hpow : (L₂ : ℝ) ^ (γ - 1) ≤ ((j : ℝ) + 1) ^ (γ - 1) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (show j + 1 ≤ L₂ by omega)) hγ_le0
          have hmul := mul_le_mul_of_nonneg_left hpow hγ0.le
          push_cast
          linarith
  · rw [← htele]
    calc ∑ j ∈ Ico l₂ l₁, (((j + 1 : ℕ) : ℝ) ^ γ - (j : ℝ) ^ γ)
        ≤ ∑ _j ∈ Ico l₂ l₁, (γ * (L₁ : ℝ) ^ (γ - 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_mem := mem_Ico.mp hj
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
          have hhi := (rpow_increment_bounds hγ0 hγ1 hj_pos).2
          have hpow : (j : ℝ) ^ (γ - 1) ≤ (L₁ : ℝ) ^ (γ - 1) :=
            Real.rpow_le_rpow_of_nonpos hL1_pos (by exact_mod_cast (show L₁ ≤ j by omega)) hγ_le0
          have hmul := mul_le_mul_of_nonneg_left hpow hγ0.le
          push_cast
          linarith
      _ = γ * ((l₁ - l₂ : ℕ) : ℝ) * (L₁ : ℝ) ^ (γ - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

/-! ## Vaughan's Identity on `Ioc a r` -/

private lemma vaughanCoeffB_one_aux (U : ℕ) (hU : 1 ≤ U) : vaughanCoeffB U 1 = 1 := by
  unfold vaughanCoeffB
  have h : (1 : ℕ).divisors.filter (fun d => d ≤ U) = {1} := by
    ext d; simp only [Nat.divisors_one, mem_filter, mem_singleton]
    exact ⟨fun hd => hd.1, fun hd => by subst hd; exact ⟨rfl, hU⟩⟩
  rw [h, Finset.sum_singleton]; simp

private lemma vaughanCoeffB_eq_zero_aux (U m : ℕ) (hm2 : 2 ≤ m) (hmU : m ≤ U) :
    vaughanCoeffB U m = 0 := by
  unfold vaughanCoeffB
  have hfilt : m.divisors.filter (fun d => d ≤ U) = m.divisors := by
    ext d; simp only [mem_filter, and_iff_left_iff_imp]
    intro hd; exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans hmU
  rw [hfilt]
  have hZ : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne (by omega : m ≠ 1)] at h
    have hrew : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hx'.1.symm⟩, hx'.2⟩
      · intro x hx y hy hxy
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hy' := Nat.mem_divisorsAntidiagonal.mp hy
        have hx1 : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 => hx'.2 (by rw [← hx'.1, h0, zero_mul]))
        exact Prod.ext hxy (Nat.eq_of_mul_eq_mul_left hx1 (hx'.1.trans (hxy ▸ hy'.1.symm)))
      · intro d hd
        have hd' := Nat.mem_divisors.mp hd
        exact ⟨(d, m / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd'.1, hd'.2⟩, rfl⟩
      · intro x hx
        have hx' := Nat.mem_divisorsAntidiagonal.mp hx
        have hx2 : x.2 ≠ 0 := fun h0 => hx'.2 (by rw [← hx'.1, h0, mul_zero])
        simp [ArithmeticFunction.zeta_apply, hx2]
    rwa [hrew] at h
  have hR : (∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by push_cast; rfl
  rw [hR, hZ, Int.cast_zero]

private lemma vaughan_pointwise_gt (U V n : ℕ) (hU : 1 ≤ U) (hVn : V < n) :
    ArithmeticFunction.vonMangoldt n =
      (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) -
      (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) -
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
  have hn : 1 ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  let Pairs := (n.divisors.filter (fun d => d ≤ U)).sigma (fun d => (n / d).divisors)
  have hlog_expand : (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ)) =
      ∑ p ∈ Pairs, ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) *
        ArithmeticFunction.vonMangoldt p.2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  have hsplit := Finset.sum_filter_add_sum_filter_not Pairs (fun p => p.2 ≤ V)
    (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2)
  have hpartA : (∑ p ∈ Pairs.filter (fun p => p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m := by
    have hrhsA : (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), vaughanCoeffA U V m) =
        ∑ x ∈ (n.divisors.filter (fun m => m ≤ U * V)).sigma
            (fun m => m.divisors.filter (fun d => d ≤ U ∧ m / d ≤ V)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (x.1 / x.2) := by
      unfold vaughanCoeffA; symm; exact Finset.sum_sigma _ _ _
    rw [hrhsA]
    refine Finset.sum_bij (fun p _ => (⟨p.1 * p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrV⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hm_dvd : p.1 * p.2 ∣ n := by
        obtain ⟨t, ht⟩ := hr_dvd
        exact ⟨t, by calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
          _ = p.1 * (p.2 * t) := by rw [ht]
          _ = p.1 * p.2 * t := by ring⟩
      have hd_pos : 0 < p.1 := Nat.pos_of_mem_divisors hdn
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        Nat.mul_le_mul hdU hrV⟩, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right p.1 p.2,
          (Nat.mul_pos hd_pos hr_pos).ne'⟩,
        hdU, by rw [Nat.mul_div_cancel_left p.2 hd_pos]; exact hrV⟩⟩
    · intro p hp q _ heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hprod : p.1 * p.2 = q.1 * q.2 := congrArg Sigma.fst heq
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1 (hprod.trans (by rw [h1]))
      cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, _⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU, hmdV⟩ := mem_filter.mp hd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hr_dvd : x.1 / x.2 ∣ n / x.2 := Nat.div_dvd_div hd_dvd_m hm_dvd
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, x.1 / x.2⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd, hnd0⟩⟩, hmdV⟩, ?_⟩
      ext
      · exact Nat.mul_div_cancel' hd_dvd_m
      · rfl
    · intro p hp
      have hp1 : 0 < p.1 := Nat.pos_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (p.1 * p.2 / p.1)
      rw [Nat.mul_div_cancel_left p.2 hp1]
  have hpartB : (∑ p ∈ Pairs.filter (fun p => ¬ p.2 ≤ V),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2) =
      ∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) := by
    have hrhs : (∑ m ∈ n.divisors.filter (fun m => V < n / m),
        vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
        ∑ x ∈ (n.divisors.filter (fun m => V < n / m)).sigma (fun m => m.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / x.1) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold vaughanCoeffB; rw [Finset.sum_mul]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => (⟨n / p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hP, hrgt⟩ := mem_filter.mp hp
      obtain ⟨hd, hr⟩ := mem_sigma.mp hP
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_dvd : p.1 ∣ n := Nat.dvd_of_mem_divisors hdn
      have hr_dvd_nd : p.2 ∣ n / p.1 := Nat.dvd_of_mem_divisors hr
      have hr_dvd_n : p.2 ∣ n := hr_dvd_nd.trans (Nat.div_dvd_of_dvd hd_dvd)
      have hm_dvd : n / p.2 ∣ n := Nat.div_dvd_of_dvd hr_dvd_n
      have hr_pos : 0 < p.2 := Nat.pos_of_mem_divisors hr
      have hdiv_back : n / (n / p.2) = p.2 := Nat.div_div_self hr_dvd_n hn0
      have hd_dvd_m : p.1 ∣ n / p.2 := by
        obtain ⟨t, ht⟩ := hr_dvd_nd
        refine ⟨t, ?_⟩
        have h1 : n = p.2 * (p.1 * t) := by
          calc n = p.1 * (n / p.1) := (Nat.mul_div_cancel' hd_dvd).symm
            _ = p.1 * (p.2 * t) := by rw [ht]
            _ = p.2 * (p.1 * t) := by ring
        rw [h1, Nat.mul_div_cancel_left _ hr_pos]
      have hm0 : n / p.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hr_dvd_n) hr_pos).ne'
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hm_dvd, hn0⟩,
        by rw [hdiv_back]; omega⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m, hm0⟩, hdU⟩⟩
    · intro p hp q hq heq
      have h1 : p.1 = q.1 := congrArg Sigma.snd heq
      have hm : n / p.2 = n / q.2 := congrArg Sigma.fst heq
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      have hq_dvd : q.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hq).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).1).1))
      have h2 : p.2 = q.2 := by
        rw [← Nat.div_div_self hp_dvd hn0, hm, Nat.div_div_self hq_dvd hn0]
      cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl
    · intro x hx
      obtain ⟨hm, hd⟩ := mem_sigma.mp hx
      obtain ⟨hmn, hnmV⟩ := mem_filter.mp hm
      obtain ⟨hdm, hdU⟩ := mem_filter.mp hd
      have hm_dvd : x.1 ∣ n := Nat.dvd_of_mem_divisors hmn
      have hd_dvd_m : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hdm
      have hd_dvd_n : x.2 ∣ n := hd_dvd_m.trans hm_dvd
      have hd_pos : 0 < x.2 := Nat.pos_of_mem_divisors hdm
      have hr_dvd_nd : n / x.1 ∣ n / x.2 := by
        obtain ⟨t, ht⟩ := hd_dvd_m
        refine ⟨t, ?_⟩
        have h1 : n = x.2 * (n / x.1 * t) := by
          calc n = x.1 * (n / x.1) := (Nat.mul_div_cancel' hm_dvd).symm
            _ = (x.2 * t) * (n / x.1) := by rw [ht]
            _ = x.2 * (n / x.1 * t) := by ring
        conv_lhs => rw [h1]
        rw [Nat.mul_div_cancel_left _ hd_pos]
      have hnd0 : n / x.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd_dvd_n) hd_pos).ne'
      refine ⟨⟨x.2, n / x.1⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd_dvd_n, hn0⟩, hdU⟩,
        Nat.mem_divisors.mpr ⟨hr_dvd_nd, hnd0⟩⟩, by change ¬ (n / x.1 ≤ V); omega⟩, ?_⟩
      ext
      · exact Nat.div_div_self hm_dvd hn0
      · rfl
    · intro p hp
      have hp_dvd : p.2 ∣ n :=
        (Nat.dvd_of_mem_divisors (mem_sigma.mp (mem_filter.mp hp).1).2).trans
          (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp (mem_filter.mp hp).1).1).1))
      change ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt p.2 =
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt (n / (n / p.2))
      rw [Nat.div_div_self hp_dvd hn0]
  have hpartB_split :
      (∑ m ∈ n.divisors.filter (fun m => V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) =
      ArithmeticFunction.vonMangoldt n +
      (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (n.divisors.filter (fun m => V < n / m)) (fun m => m ≤ U)]
    congr 1
    · have h1mem : 1 ∈ (n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn0⟩, by simpa using hVn⟩, hU⟩
      rw [← Finset.add_sum_erase _ _ h1mem, vaughanCoeffB_one_aux U hU, one_mul, Nat.div_one]
      have hrest0 : ∑ m ∈ ((n.divisors.filter (fun m => V < n / m)).filter (fun m => m ≤ U)).erase 1,
          vaughanCoeffB U m * ArithmeticFunction.vonMangoldt (n / m) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        obtain ⟨hm1, hmf⟩ := mem_erase.mp hm
        obtain ⟨hmd, hmU⟩ := mem_filter.mp hmf
        have hmpos : 0 < m := Nat.pos_of_mem_divisors (mem_filter.mp hmd).1
        rw [vaughanCoeffB_eq_zero_aux U m (by omega) hmU, zero_mul]
      rw [hrest0, add_zero]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [mem_filter]
      exact ⟨fun ⟨⟨hd, hnm⟩, hnot⟩ => ⟨hd, by omega, hnm⟩, fun ⟨hd, hgt, hnm⟩ => ⟨⟨hd, hnm⟩, by omega⟩⟩
  linarith [hlog_expand, hsplit, hpartA, hpartB, hpartB_split]

/-- Vaughan decomposition of `∑_{n ∈ Ioc a r} Λ(n) F(n)` for `V ≤ a ≤ r`. -/
lemma vaughan_decomp_Ioc {U V a r : ℕ} (hU : 1 ≤ U) (hV : 1 ≤ V) (hVa : V ≤ a) (har : a ≤ r)
    (F : ℕ → ℂ) :
    ∑ n ∈ Ioc a r, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
      (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc (a / d) (r / d), (Real.log (k : ℝ) : ℂ) * F (d * k)) -
      (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) *
        ∑ k ∈ Ioc (a / m) (r / m), F (m * k)) -
      (∑ m ∈ Ioc U (r / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Ioc (max V (a / m)) (r / m), (ArithmeticFunction.vonMangoldt k : ℂ) * F (m * k)) := by
  have hpoint : ∑ n ∈ Ioc a r, (ArithmeticFunction.vonMangoldt n : ℂ) * F n =
      (∑ n ∈ Ioc a r, (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n) -
      (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
          (vaughanCoeffA U V m : ℂ)) * F n) -
      (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
          (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) * F n) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hVn : V < n := lt_of_le_of_lt hVa (mem_Ioc.mp hn).1
    have hvp := vaughan_pointwise_gt U V n hU hVn
    have hvpC : (ArithmeticFunction.vonMangoldt n : ℂ) =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V), (vaughanCoeffA U V m : ℂ)) -
        (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
            (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) := by
      rw [hvp]; push_cast; rfl
    rw [hvpC]; ring
  rw [hpoint]
  -- Swap each of the three divisor sums
  have hS1 : (∑ n ∈ Ioc a r, (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n) =
      ∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc (a / d) (r / d), (Real.log (k : ℝ) : ℂ) * F (d * k) := by
    have hlhs : (∑ n ∈ Ioc a r, (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (Real.log ((n / d : ℕ) : ℝ) : ℂ)) * F n) =
        ∑ p ∈ (Ioc a r).sigma (fun n => n.divisors.filter (fun d => d ≤ U)),
          ((ArithmeticFunction.moebius p.2 : ℤ) : ℂ) * (Real.log ((p.1 / p.2 : ℕ) : ℝ) : ℂ) * F p.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_mul _ _ _
    have hrhs : (∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc (a / d) (r / d), (Real.log (k : ℝ) : ℂ) * F (d * k)) =
        ∑ q ∈ (Icc 1 U).sigma (fun d => Ioc (a / d) (r / d)),
          ((ArithmeticFunction.moebius q.1 : ℤ) : ℂ) * ((Real.log (q.2 : ℝ) : ℂ) * F (q.1 * q.2)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hn, hd⟩ := mem_sigma.mp hp
      obtain ⟨ha_lt, hn_le⟩ := mem_Ioc.mp hn
      obtain ⟨hdn, hdU⟩ := mem_filter.mp hd
      have hd_pos : 0 < p.2 := Nat.pos_of_mem_divisors hdn
      have hd_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hdn
      have hmul : p.1 / p.2 * p.2 = p.1 := Nat.div_mul_cancel hd_dvd
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd_pos, hdU⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul hd_pos, hmul]; exact ha_lt
      · rw [Nat.le_div_iff_mul_le hd_pos, hmul]; exact hn_le
    · intro p hp q hq heq
      have h2 : p.2 = q.2 := congrArg Sigma.fst heq
      have hdiv : p.1 / p.2 = q.1 / q.2 := congrArg Sigma.snd heq
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      have hq_dvd : q.2 ∣ q.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hq).2).1
      have h1 : p.1 = q.1 := by
        rw [← Nat.mul_div_cancel' hp_dvd, hdiv, h2, Nat.mul_div_cancel' hq_dvd]
      cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl
    · intro q hq
      obtain ⟨hd, hk⟩ := mem_sigma.mp hq
      obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
      obtain ⟨hk_lo, hk_hi⟩ := mem_Ioc.mp hk
      have ha_lt : a < q.1 * q.2 := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hd1).mp hk_lo
      have hr_le : q.1 * q.2 ≤ r := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hk_hi
      have hne0 : q.1 * q.2 ≠ 0 := by omega
      refine ⟨⟨q.1 * q.2, q.1⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha_lt, hr_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hne0⟩, hdU⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hd1))
    · intro p hp
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      dsimp only
      rw [Nat.mul_div_cancel' hp_dvd]; ring
  have hS2 : (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
        (vaughanCoeffA U V m : ℂ)) * F n) =
      ∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) * ∑ k ∈ Ioc (a / m) (r / m), F (m * k) := by
    have hlhs : (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => m ≤ U * V),
        (vaughanCoeffA U V m : ℂ)) * F n) =
        ∑ p ∈ (Ioc a r).sigma (fun n => n.divisors.filter (fun m => m ≤ U * V)),
          (vaughanCoeffA U V p.2 : ℂ) * F p.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_mul _ _ _
    have hrhs : (∑ m ∈ Icc 1 (U * V), (vaughanCoeffA U V m : ℂ) * ∑ k ∈ Ioc (a / m) (r / m), F (m * k)) =
        ∑ q ∈ (Icc 1 (U * V)).sigma (fun m => Ioc (a / m) (r / m)),
          (vaughanCoeffA U V q.1 : ℂ) * F (q.1 * q.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hn, hm⟩ := mem_sigma.mp hp
      obtain ⟨ha_lt, hn_le⟩ := mem_Ioc.mp hn
      obtain ⟨hmn, hmUV⟩ := mem_filter.mp hm
      have hm_pos : 0 < p.2 := Nat.pos_of_mem_divisors hmn
      have hm_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hmn
      have hmul : p.1 / p.2 * p.2 = p.1 := Nat.div_mul_cancel hm_dvd
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hm_pos, hmUV⟩, mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · rw [Nat.div_lt_iff_lt_mul hm_pos, hmul]; exact ha_lt
      · rw [Nat.le_div_iff_mul_le hm_pos, hmul]; exact hn_le
    · intro p hp q hq heq
      have h2 : p.2 = q.2 := congrArg Sigma.fst heq
      have hdiv : p.1 / p.2 = q.1 / q.2 := congrArg Sigma.snd heq
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      have hq_dvd : q.2 ∣ q.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hq).2).1
      have h1 : p.1 = q.1 := by
        rw [← Nat.mul_div_cancel' hp_dvd, hdiv, h2, Nat.mul_div_cancel' hq_dvd]
      cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl
    · intro q hq
      obtain ⟨hm, hk⟩ := mem_sigma.mp hq
      obtain ⟨hm1, hmUV⟩ := mem_Icc.mp hm
      obtain ⟨hk_lo, hk_hi⟩ := mem_Ioc.mp hk
      have ha_lt : a < q.1 * q.2 := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm1).mp hk_lo
      have hr_le : q.1 * q.2 ≤ r := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hk_hi
      have hne0 : q.1 * q.2 ≠ 0 := by omega
      refine ⟨⟨q.1 * q.2, q.1⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha_lt, hr_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hne0⟩, hmUV⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hm1))
    · intro p hp
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      dsimp only
      rw [Nat.mul_div_cancel' hp_dvd]
  have hS3 : (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) * F n) =
      ∑ m ∈ Ioc U (r / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Ioc (max V (a / m)) (r / m), (ArithmeticFunction.vonMangoldt k : ℂ) * F (m * k) := by
    have hlhs : (∑ n ∈ Ioc a r, (∑ m ∈ n.divisors.filter (fun m => U < m ∧ V < n / m),
        (vaughanCoeffB U m : ℂ) * (ArithmeticFunction.vonMangoldt (n / m) : ℂ)) * F n) =
        ∑ p ∈ (Ioc a r).sigma (fun n => n.divisors.filter (fun m => U < m ∧ V < n / m)),
          (vaughanCoeffB U p.2 : ℂ) * (ArithmeticFunction.vonMangoldt (p.1 / p.2) : ℂ) * F p.1 := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_mul _ _ _
    have hrhs : (∑ m ∈ Ioc U (r / V), (vaughanCoeffB U m : ℂ) *
        ∑ k ∈ Ioc (max V (a / m)) (r / m), (ArithmeticFunction.vonMangoldt k : ℂ) * F (m * k)) =
        ∑ q ∈ (Ioc U (r / V)).sigma (fun m => Ioc (max V (a / m)) (r / m)),
          (vaughanCoeffB U q.1 : ℂ) * ((ArithmeticFunction.vonMangoldt q.2 : ℂ) * F (q.1 * q.2)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hn, hm⟩ := mem_sigma.mp hp
      obtain ⟨ha_lt, hn_le⟩ := mem_Ioc.mp hn
      obtain ⟨hmn, hmU, hVlt⟩ := mem_filter.mp hm
      have hm_pos : 0 < p.2 := Nat.pos_of_mem_divisors hmn
      have hm_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors hmn
      have hmul : p.1 / p.2 * p.2 = p.1 := Nat.div_mul_cancel hm_dvd
      have hmV_le : p.2 * V ≤ r := by
        calc p.2 * V ≤ p.2 * (p.1 / p.2) := Nat.mul_le_mul_left p.2 hVlt.le
          _ = p.1 := Nat.mul_div_cancel' hm_dvd
          _ ≤ r := hn_le
      refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hmU, (Nat.le_div_iff_mul_le hV).mpr hmV_le⟩,
        mem_Ioc.mpr ⟨max_lt hVlt (by rw [Nat.div_lt_iff_lt_mul hm_pos, hmul]; exact ha_lt),
          by rw [Nat.le_div_iff_mul_le hm_pos, hmul]; exact hn_le⟩⟩
    · intro p hp q hq heq
      have h2 : p.2 = q.2 := congrArg Sigma.fst heq
      have hdiv : p.1 / p.2 = q.1 / q.2 := congrArg Sigma.snd heq
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      have hq_dvd : q.2 ∣ q.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hq).2).1
      have h1 : p.1 = q.1 := by
        rw [← Nat.mul_div_cancel' hp_dvd, hdiv, h2, Nat.mul_div_cancel' hq_dvd]
      cases p; cases q; simp only at h1 h2; subst h1; subst h2; rfl
    · intro q hq
      obtain ⟨hm, hk⟩ := mem_sigma.mp hq
      obtain ⟨hmU, _⟩ := mem_Ioc.mp hm
      obtain ⟨hk_lo, hk_hi⟩ := mem_Ioc.mp hk
      have hm1 : 1 ≤ q.1 := by omega
      have hVk : V < q.2 := lt_of_le_of_lt (le_max_left _ _) hk_lo
      have ham_lt : a / q.1 < q.2 := lt_of_le_of_lt (le_max_right _ _) hk_lo
      have ha_lt : a < q.1 * q.2 := by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hm1).mp ham_lt
      have hr_le : q.1 * q.2 ≤ r := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm1).mp hk_hi
      have hne0 : q.1 * q.2 ≠ 0 := by omega
      refine ⟨⟨q.1 * q.2, q.1⟩, mem_sigma.mpr ⟨mem_Ioc.mpr ⟨ha_lt, hr_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, hne0⟩, hmU,
          by rw [Nat.mul_div_cancel_left q.2 hm1]; exact hVk⟩⟩, ?_⟩
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hm1))
    · intro p hp
      have hp_dvd : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hp).2).1
      dsimp only
      rw [Nat.mul_div_cancel' hp_dvd]; ring
  rw [hS1, hS2, hS3]

/-! ## Type I Bound via Third-Derivative van der Corput -/

private lemma typeI_inner_vdc3 {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {X m h a₀ b₀ : ℕ} (hm : 1 ≤ m) (hh : 1 ≤ h) (ha0 : 1 ≤ a₀) (hab : a₀ ≤ b₀)
    (hba : (b₀ : ℝ) ≤ 4 * (a₀ : ℝ))
    (hb_lo : (X : ℝ) / (4 * (m : ℝ)) ≤ (b₀ : ℝ))
    (hb_hi : (b₀ : ℝ) ≤ (X : ℝ) / (m : ℝ)) (α : ℝ) :
    let cγ : ℝ := γ * (1 - γ) * (2 - γ)
    ‖∑ k ∈ Ioc a₀ b₀, ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((m * k : ℕ) : ℝ) ^ γ)‖ ≤
      1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) +
        cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6)) := by
  intro cγ
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh_ge1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hb0_pos : (0 : ℝ) < b₀ := by exact_mod_cast (show 0 < b₀ by omega)
  have hX_pos : (0 : ℝ) < X := by
    have : 0 < (X : ℝ) / (m : ℝ) := lt_of_lt_of_le hb0_pos hb_hi
    exact (div_pos_iff_of_pos_right hm_pos).mp this
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]
    have h1 : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : 0 < 2 - γ := by linarith
    positivity
  have hcγ_le2 : cγ ≤ 2 := by
    dsimp only [cγ]
    have h1 : 0 ≤ 1 - γ := by linarith
    have h2 : 1 - γ ≤ 1 := by linarith
    have h3 : 2 - γ ≤ 2 := by linarith
    have h12 : γ * (1 - γ) ≤ 1 := by nlinarith
    nlinarith
  have hrew : ∑ k ∈ Ioc a₀ b₀,
      ePhase (α * ((m * k : ℕ) : ℝ) ^ 2 + (h : ℝ) * ((m * k : ℕ) : ℝ) ^ γ) =
      ∑ k ∈ Ioc a₀ b₀,
        ePhase ((α * (m : ℝ) ^ 2) * (k : ℝ) ^ 2 + ((h : ℝ) * (m : ℝ) ^ γ) * (k : ℝ) ^ γ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [Nat.cast_mul, Real.mul_rpow hm_pos.le (Nat.cast_nonneg k)]
    ring
  rw [hrew]
  have hB_pos : 0 < (h : ℝ) * (m : ℝ) ^ γ := by positivity
  have hvdc' := quad_rpow_vdc3_std (A := α * (m : ℝ) ^ 2) (B := (h : ℝ) * (m : ℝ) ^ γ) (K := 4)
    ha0 hab hγ0 hγ1 hB_pos.ne' (by norm_num) hba
  dsimp only at hvdc'
  set lam₃ : ℝ := |(h : ℝ) * (m : ℝ) ^ γ| * γ * (1 - γ) * (2 - γ) * (b₀ : ℝ) ^ (γ - 3)
  have hlam_eq : lam₃ = cγ * (h : ℝ) * (m : ℝ) ^ γ * (b₀ : ℝ) ^ (γ - 3) := by
    dsimp only [lam₃, cγ]
    rw [abs_of_pos hB_pos]; ring
  have hlam_pos : 0 < lam₃ := by rw [hlam_eq]; positivity
  have hL_le : ((b₀ - a₀ : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
    have h1 : ((b₀ - a₀ : ℕ) : ℝ) ≤ (b₀ : ℝ) := by exact_mod_cast Nat.sub_le b₀ a₀
    exact h1.trans hb_hi
  -- Upper bound for lam₃
  have hlam_hi : lam₃ ≤ 128 * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3) := by
    rw [hlam_eq]
    have hpow : (b₀ : ℝ) ^ (γ - 3) ≤ 64 * (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) := by
      have h1 : (b₀ : ℝ) ^ (γ - 3) ≤ ((X : ℝ) / (4 * (m : ℝ))) ^ (γ - 3) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hb_lo (by linarith)
      have h2 : ((X : ℝ) / (4 * (m : ℝ))) ^ (γ - 3) =
          (4 : ℝ) ^ (3 - γ) * (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) := by
        rw [Real.div_rpow hX_pos.le (by positivity), Real.mul_rpow (by norm_num) hm_pos.le,
          div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          ← Real.rpow_neg hm_pos.le]
        have hneg : -(γ - 3) = 3 - γ := by ring
        rw [hneg]; ring
      have h4_le : (4 : ℝ) ^ (3 - γ) ≤ 64 := by
        calc (4 : ℝ) ^ (3 - γ) ≤ (4 : ℝ) ^ (3 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 64 := by norm_num
      calc (b₀ : ℝ) ^ (γ - 3) ≤ (4 : ℝ) ^ (3 - γ) * (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) :=
            h1.trans_eq h2
        _ ≤ 64 * (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)
    calc cγ * (h : ℝ) * (m : ℝ) ^ γ * (b₀ : ℝ) ^ (γ - 3)
        ≤ 2 * (h : ℝ) * (m : ℝ) ^ γ * (64 * (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3)) := by
          have hc1 : cγ * (h : ℝ) * (m : ℝ) ^ γ ≤ 2 * (h : ℝ) * (m : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcγ_le2 hh_pos.le) (by positivity)
          exact mul_le_mul hc1 hpow (by positivity) (by positivity)
      _ = 128 * (h : ℝ) * ((m : ℝ) ^ γ * (m : ℝ) ^ (3 - γ)) * (X : ℝ) ^ (γ - 3) := by ring
      _ = 128 * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3) := by
          rw [← Real.rpow_add hm_pos, show γ + (3 - γ) = 3 by ring]
  -- Lower bound for lam₃
  have hlam_lo : cγ * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3) ≤ lam₃ := by
    rw [hlam_eq]
    have hpow : (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) ≤ (b₀ : ℝ) ^ (γ - 3) := by
      have h1 : ((X : ℝ) / (m : ℝ)) ^ (γ - 3) ≤ (b₀ : ℝ) ^ (γ - 3) :=
        Real.rpow_le_rpow_of_nonpos hb0_pos hb_hi (by linarith)
      have h2 : ((X : ℝ) / (m : ℝ)) ^ (γ - 3) = (m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3) := by
        rw [Real.div_rpow hX_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
        rw [show -(γ - 3) = 3 - γ by ring]; ring
      exact h2 ▸ h1
    calc cγ * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3)
        = cγ * (h : ℝ) * ((m : ℝ) ^ γ * (m : ℝ) ^ (3 - γ)) * (X : ℝ) ^ (γ - 3) := by
          rw [← Real.rpow_add hm_pos, show γ + (3 - γ) = 3 by ring]
      _ = cγ * (h : ℝ) * (m : ℝ) ^ γ * ((m : ℝ) ^ (3 - γ) * (X : ℝ) ^ (γ - 3)) := by ring
      _ ≤ cγ * (h : ℝ) * (m : ℝ) ^ γ * (b₀ : ℝ) ^ (γ - 3) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  -- Bound Term A
  have htA : ((b₀ - a₀ : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6) ≤
      3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) := by
    have hlam16 : lam₃ ^ ((1 : ℝ) / 6) ≤
        3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((γ - 3) / 6) := by
      have h128 : (128 : ℝ) ^ ((1 : ℝ) / 6) ≤ 3 := by
        have : (128 : ℝ) ≤ (3 : ℝ) ^ (6 : ℕ) := by norm_num
        calc (128 : ℝ) ^ ((1 : ℝ) / 6) ≤ ((3 : ℝ) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow (by norm_num) this (by norm_num)
          _ = 3 := by rw [← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
      calc lam₃ ^ ((1 : ℝ) / 6)
          ≤ (128 * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3)) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow (by positivity) hlam_hi (by norm_num)
        _ = (128 : ℝ) ^ ((1 : ℝ) / 6) * (h : ℝ) ^ ((1 : ℝ) / 6) *
              ((m : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 6) * ((X : ℝ) ^ (γ - 3)) ^ ((1 : ℝ) / 6) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) hh_pos.le]
        _ = (128 : ℝ) ^ ((1 : ℝ) / 6) * (h : ℝ) ^ ((1 : ℝ) / 6) *
              (m : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((γ - 3) / 6) := by
            rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hX_pos.le,
              show (3 : ℝ) * ((1 : ℝ) / 6) = (1 : ℝ) / 2 by norm_num,
              show (γ - 3) * ((1 : ℝ) / 6) = (γ - 3) / 6 by ring]
        _ ≤ 3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((γ - 3) / 6) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h128 (by positivity)) (by positivity)) (by positivity)
    calc ((b₀ - a₀ : ℕ) : ℝ) * lam₃ ^ ((1 : ℝ) / 6)
        ≤ ((X : ℝ) / (m : ℝ)) * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ ((1 : ℝ) / 2) *
            (X : ℝ) ^ ((γ - 3) / 6)) :=
          mul_le_mul hL_le hlam16 (by positivity) (by positivity)
      _ = 3 * (h : ℝ) ^ ((1 : ℝ) / 6) * ((m : ℝ) ^ (-(1 : ℝ)) * (m : ℝ) ^ ((1 : ℝ) / 2)) *
            ((X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ ((γ - 3) / 6)) := by
          rw [Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv]; ring
      _ = 3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hX_pos,
            show -(1 : ℝ) + (1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num,
            show (1 : ℝ) + (γ - 3) / 6 = (3 + γ) / 6 by ring]
  -- Bound Term B
  have htB : ((b₀ - a₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ)) ≤
      cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6) := by
    have hL12 : ((b₀ - a₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc ((b₀ - a₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((X : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hL_le (by norm_num)
        _ = (X : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.div_rpow hX_pos.le hm_pos.le, div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
    have hlam_n16 : lam₃ ^ (-(1 / 6 : ℝ)) ≤
        cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 6) := by
      have hh_n16 : (h : ℝ) ^ (-(1 / 6 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hh_ge1 (by norm_num)
      calc lam₃ ^ (-(1 / 6 : ℝ))
          ≤ (cγ * (h : ℝ) * (m : ℝ) ^ (3 : ℝ) * (X : ℝ) ^ (γ - 3)) ^ (-(1 / 6 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lo (by norm_num)
        _ = cγ ^ (-(1 / 6 : ℝ)) * (h : ℝ) ^ (-(1 / 6 : ℝ)) *
              ((m : ℝ) ^ (3 : ℝ)) ^ (-(1 / 6 : ℝ)) * ((X : ℝ) ^ (γ - 3)) ^ (-(1 / 6 : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hcγ_pos.le hh_pos.le]
        _ = cγ ^ (-(1 / 6 : ℝ)) * (h : ℝ) ^ (-(1 / 6 : ℝ)) *
              (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 6) := by
            rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hX_pos.le,
              show (3 : ℝ) * (-(1 / 6 : ℝ)) = -(1 / 2 : ℝ) by norm_num,
              show (γ - 3) * (-(1 / 6 : ℝ)) = (3 - γ) / 6 by ring]
        _ ≤ cγ ^ (-(1 / 6 : ℝ)) * 1 * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 6) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hh_n16 (by positivity)) (by positivity)) (by positivity)
        _ = cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 6) := by ring
    calc ((b₀ - a₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 2) * lam₃ ^ (-(1 / 6 : ℝ))
        ≤ ((X : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            (cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 - γ) / 6)) :=
          mul_le_mul hL12 hlam_n16 (by positivity) (by positivity)
      _ = cγ ^ (-(1 / 6 : ℝ)) * ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            ((X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((3 - γ) / 6)) := by ring
      _ = cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6) := by
          rw [← Real.rpow_add hm_pos, ← Real.rpow_add hX_pos,
            show (-(1 / 2 : ℝ)) + (-(1 / 2 : ℝ)) = -(1 : ℝ) by norm_num,
            show ((1 : ℝ) / 2) + (3 - γ) / 6 = (6 - γ) / 6 by ring]
  have hconst : (20 : ℝ) * (4 : ℝ) ^ 3 + 20 = 1300 := by norm_num
  rw [hconst] at hvdc'
  exact hvdc'.trans (mul_le_mul_of_nonneg_left (add_le_add htA htB) (by norm_num))

lemma typeI_S1_S2_bound {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1)
    {X : ℕ} (hX : 2 ^ 30 ≤ X) {r : ℕ} (hr : r ∈ Ioc (X / 2) X) (α : ℝ) :
    let cγ : ℝ := γ * (1 - γ) * (2 - γ)
    let U : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 6)⌋₊
    let H : ℕ := max 2 ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊
    let F : ℕ → ℕ → ℂ := fun h n => ePhase (α * (n : ℝ) ^ 2 + (h : ℝ) * (n : ℝ) ^ γ)
    (∑ h ∈ Icc 1 H,
      ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖) +
    (∑ h ∈ Icc 1 H,
      ‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖) ≤
      24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) * (Real.log (X : ℝ) + 1) ^ 2 *
        (X : ℝ) ^ ((9 : ℝ) / 10) := by
  intro cγ U H F
  have hγ0 : 0 < γ := by linarith
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
  have hU_le : (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le (by positivity)
  have hUV_le_X13 : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
    push_cast
    calc (U : ℝ) * (U : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((1 : ℝ) / 6) :=
          mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
      _ = (X : ℝ) ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hX_pos]; norm_num
  have hX13_le_X4 : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) / 4 := by
    have hX23 : (4 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := by
      have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX
      calc (4 : ℝ) ≤ ((2 : ℝ) ^ (30 : ℕ)) ^ ((2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hX23 (Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 3))
    rw [← Real.rpow_add hX_pos, show ((1 : ℝ) / 3) + ((2 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  have hUV_le_X4 : U * U ≤ X / 4 := by
    have h1 : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) / 4 := hUV_le_X13.trans hX13_le_X4
    have h2 : ((4 * (U * U) : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast at h1 ⊢; linarith
    have h3 : 4 * (U * U) ≤ X := by exact_mod_cast h2
    omega
  have hH_le : (H : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
    have hge2 : (2 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
      have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((30 : ℝ) * ((2 : ℝ) / 55)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (30 : ℕ)) ^ ((2 : ℝ) / 55) := by
            rw [← Real.rpow_natCast (2 : ℝ) 30, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
    have hfl : 2 ≤ ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := Nat.le_floor hge2
    have hHeq : H = ⌊(X : ℝ) ^ ((2 : ℝ) / 55)⌋₊ := max_eq_right hfl
    rw [hHeq]; exact Nat.floor_le (by positivity)
  have hU_ge1 : 1 ≤ U := by
    have hge : (2 : ℝ) ^ (30 : ℕ) ≤ (X : ℝ) := by exact_mod_cast hX
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow hX_ge1 (by norm_num)
    exact Nat.le_floor h1
  have hcγ_pos : 0 < cγ := by
    dsimp only [cγ]
    have h1 : 0 < 1 - γ := sub_pos.mpr hγ_hi
    have h2 : 0 < 2 - γ := by linarith
    positivity
  -- Common inner bound for any `1 ≤ m ≤ U * U` and any `b₀ ∈ Ioc ((X/2)/m) (r/m)`
  have hinner : ∀ h ∈ Icc 1 H, ∀ m ∈ Icc 1 (U * U), ∀ b₀ ∈ Ioc ((X / 2) / m) (r / m),
      ‖∑ k ∈ Ioc ((X / 2) / m) b₀, F h (m * k)‖ ≤
        1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) +
          cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6)) := by
    intro h hh m hm b₀ hb0
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hm_le : m ≤ X / 4 := (mem_Icc.mp hm).2.trans hUV_le_X4
    have hh1 : 1 ≤ h := (mem_Icc.mp hh).1
    have hq_ge : 2 ≤ (X / 2) / m := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < m)]; omega
    have ha0 : 1 ≤ (X / 2) / m := by omega
    have hb0_mem := mem_Ioc.mp hb0
    have hab : (X / 2) / m ≤ b₀ := hb0_mem.1.le
    have hba : (b₀ : ℝ) ≤ 4 * (((X / 2) / m : ℕ) : ℝ) := by
      have hrX : r ≤ X := (mem_Ioc.mp hr).2
      have h1 : b₀ ≤ X / m := hb0_mem.2.trans (Nat.div_le_div_right hrX)
      have h2 : X / m ≤ 4 * ((X / 2) / m) := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < m)]
        have hlt : X / 2 < ((X / 2) / m + 1) * m := by
          have := Nat.lt_div_mul_add (a := X / 2) (by omega : 0 < m)
          linarith
        have h3 : (X / 2) / m + 1 ≤ 2 * ((X / 2) / m) := by omega
        have h4 : X ≤ 2 * (X / 2) + 1 := by omega
        nlinarith
      exact_mod_cast h1.trans h2
    have hb_lo : (X : ℝ) / (4 * (m : ℝ)) ≤ (b₀ : ℝ) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [div_le_iff₀ (by positivity)]
      have hlt : X / 2 < ((X / 2) / m + 1) * m := by
        have := Nat.lt_div_mul_add (a := X / 2) (by omega : 0 < m); linarith
      have h1 : (X / 2) / m + 1 ≤ 2 * b₀ := by omega
      have h2 : X ≤ 4 * m * b₀ := by nlinarith [show X ≤ 2 * (X / 2) + 1 by omega]
      exact_mod_cast (show X ≤ b₀ * (4 * m) by linarith)
    have hb_hi : (b₀ : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      rw [le_div_iff₀ hm_pos]
      have h1 : b₀ * m ≤ r := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp hb0_mem.2
      exact_mod_cast h1.trans (mem_Ioc.mp hr).2
    exact typeI_inner_vdc3 hγ0 hγ_hi hm1 hh1 ha0 hab hba hb_lo hb_hi α
  -- Bound a single `m`-sum and sum over `h ∈ Icc 1 H`
  have hsingle_h : ∀ h ∈ Icc 1 H,
      (‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖) +
      (‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖) ≤
      3 * (Real.log (X : ℝ) + 1) * ∑ m ∈ Icc 1 (U * U),
        1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) +
          cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6)) := by
    intro h hh
    let B : ℕ → ℝ := fun m =>
      1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) +
        cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6))
    have hB_nn : ∀ m : ℕ, 0 ≤ B m := fun m => by
      dsimp only [B]; positivity
    have h1 : ‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ ≤
        2 * (Real.log (X : ℝ) + 1) * ∑ m ∈ Icc 1 (U * U), B m := by
      have hsub : Icc 1 U ⊆ Icc 1 (U * U) :=
        Icc_subset_Icc le_rfl (Nat.le_mul_self U)
      calc _ ≤ ∑ d ∈ Icc 1 U, ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ Icc 1 U, (2 * (Real.log (X : ℝ) + 1)) * B d := by
            refine Finset.sum_le_sum fun d hd => ?_
            rw [norm_mul, Complex.norm_intCast]
            have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast abs_moebius_le_one_aux d
            have hinner_d : ‖∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ ≤
                2 * (Real.log (X : ℝ) + 1) * B d := by
              have hd_mem := mem_Icc.mp (hsub hd)
              have hr_le : r / d ≤ X := (Nat.div_le_self r d).trans (mem_Ioc.mp hr).2
              have hq1 : 1 ≤ r / d := by
                have hd1 : 1 ≤ d := hd_mem.1
                have hdX4 : d ≤ X / 4 := hd_mem.2.trans hUV_le_X4
                have hr_gt : X / 2 < r := (mem_Ioc.mp hr).1
                rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]; omega
              have hab : (X / 2) / d ≤ r / d := Nat.div_le_div_right (mem_Ioc.mp hr).1.le
              have habel := abel_log_Ioc_bound hab hq1 (fun k => F h (d * k)) (hB_nn d)
                (fun b₀ hb0 => hinner h hh d (hsub hd) b₀ hb0)
              have hlog_le : Real.log ((r / d : ℕ) : ℝ) ≤ Real.log (X : ℝ) + 1 := by
                have hpos : (0 : ℝ) < (r / d : ℕ) := by exact_mod_cast (show 0 < r / d by omega)
                have hleR : ((r / d : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hr_le
                linarith [Real.log_le_log hpos hleR]
              calc _ ≤ 2 * Real.log ((r / d : ℕ) : ℝ) * B d := habel
                _ ≤ 2 * (Real.log (X : ℝ) + 1) * B d :=
                    mul_le_mul_of_nonneg_right (by linarith) (hB_nn d)
            calc |(ArithmeticFunction.moebius d : ℝ)| * _
                ≤ 1 * (2 * (Real.log (X : ℝ) + 1) * B d) :=
                  mul_le_mul hmu hinner_d (norm_nonneg _) zero_le_one
              _ = _ := by ring
        _ = 2 * (Real.log (X : ℝ) + 1) * ∑ d ∈ Icc 1 U, B d := by rw [← Finset.mul_sum]
        _ ≤ 2 * (Real.log (X : ℝ) + 1) * ∑ m ∈ Icc 1 (U * U), B m :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hB_nn m) (by positivity)
    have h2 : ‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
        ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖ ≤
        (Real.log (X : ℝ) + 1) * ∑ m ∈ Icc 1 (U * U), B m := by
      calc _ ≤ ∑ m ∈ Icc 1 (U * U), ‖(vaughanCoeffA U U m : ℂ) *
              ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Icc 1 (U * U), (Real.log (X : ℝ) + 1) * B m := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
            have hmX : m ≤ X := ((mem_Icc.mp hm).2.trans hUV_le_X4).trans (Nat.div_le_self X 4)
            have ha_le : |vaughanCoeffA U U m| ≤ Real.log (X : ℝ) + 1 := by
              have h1 := abs_vaughanCoeffA_le U U m
              have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
              have hmX_R : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast hmX
              have h2 := Real.log_le_log hm_posR hmX_R
              linarith
            have hsum_le : ‖∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖ ≤ B m := by
              by_cases hemp : (X / 2) / m < r / m
              · exact hinner h hh m hm (r / m) (mem_Ioc.mpr ⟨hemp, le_rfl⟩)
              · rw [Ioc_eq_empty_of_le (by omega), sum_empty, norm_zero]; exact hB_nn m
            exact mul_le_mul ha_le hsum_le (norm_nonneg _) (by positivity)
        _ = (Real.log (X : ℝ) + 1) * ∑ m ∈ Icc 1 (U * U), B m := by rw [← Finset.mul_sum]
    linarith
  -- Sum over `h ∈ Icc 1 H`
  have hm_half : ∑ m ∈ Icc 1 (U * U), (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 6) := by
    calc _ ≤ 2 * ((U * U : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := sum_Icc_rpow_neg_half_le (U * U)
      _ ≤ 2 * ((X : ℝ) ^ ((1 : ℝ) / 3)) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hUV_le_X13 (by norm_num)) (by norm_num)
      _ = 2 * (X : ℝ) ^ ((1 : ℝ) / 6) := by rw [← Real.rpow_mul hX_pos.le]; norm_num
  have hm_inv : ∑ m ∈ Icc 1 (U * U), (m : ℝ) ^ (-(1 : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
    have hrew : ∑ m ∈ Icc 1 (U * U), (m : ℝ) ^ (-(1 : ℝ)) = ∑ m ∈ Icc 1 (U * U), ((m : ℝ)⁻¹) :=
      Finset.sum_congr rfl fun m _ => Real.rpow_neg_one (m : ℝ)
    rw [hrew]
    have hUV1 : 1 ≤ U * U := Nat.mul_pos hU_ge1 hU_ge1
    have hUVX : U * U ≤ X := hUV_le_X4.trans (Nat.div_le_self X 4)
    calc _ ≤ Real.log ((U * U : ℕ) : ℝ) + 1 := sum_Icc_inv_le (U * U) hUV1
      _ ≤ Real.log (X : ℝ) + 1 := by
          have h1 : (0 : ℝ) < ((U * U : ℕ) : ℝ) := by exact_mod_cast (show 0 < U * U by omega)
          have h2 : ((U * U : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUVX
          linarith [Real.log_le_log h1 h2]
  have hh_16 : ∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 6) ≤ (X : ℝ) ^ ((7 : ℝ) / 165) := by
    calc ∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 6)
        ≤ ∑ _h ∈ Icc 1 H, (H : ℝ) ^ ((1 : ℝ) / 6) :=
          Finset.sum_le_sum fun h hh =>
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hh).2) (by norm_num)
      _ = (H : ℝ) * (H : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
      _ ≤ (X : ℝ) ^ ((2 : ℝ) / 55) * ((X : ℝ) ^ ((2 : ℝ) / 55)) ^ ((1 : ℝ) / 6) :=
          mul_le_mul hH_le (Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le (by norm_num))
            (by positivity) (by positivity)
      _ = (X : ℝ) ^ ((7 : ℝ) / 165) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have hh_1 : ∑ _h ∈ Icc 1 H, (1 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 55) := by
    rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul, mul_one]
    exact hH_le
  have hexpA : (X : ℝ) ^ ((7 : ℝ) / 165) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6) ≤
      (X : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  have hexpB : (X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((6 - γ) / 6) ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  rw [← Finset.sum_add_distrib]
  have hsum_step : ∑ h ∈ Icc 1 H,
      (‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ +
       ‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
          ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖) ≤
      3900 * (Real.log (X : ℝ) + 1) *
        (6 * (X : ℝ) ^ ((9 : ℝ) / 10) +
          cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((9 : ℝ) / 10)) := by
    have hle1 : ∑ h ∈ Icc 1 H,
        (‖∑ d ∈ Icc 1 U, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            ∑ k ∈ Ioc ((X / 2) / d) (r / d), (Real.log (k : ℝ) : ℂ) * F h (d * k)‖ +
         ‖∑ m ∈ Icc 1 (U * U), (vaughanCoeffA U U m : ℂ) *
            ∑ k ∈ Ioc ((X / 2) / m) (r / m), F h (m * k)‖) ≤
        ∑ h ∈ Icc 1 H, 3 * (Real.log (X : ℝ) + 1) *
        (1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (2 * (X : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((3 + γ) / 6) +
          cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((6 - γ) / 6))) := by
      refine Finset.sum_le_sum fun h hh => (hsingle_h h hh).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine add_le_add ?_ ?_
      · have hfac : ∑ m ∈ Icc 1 (U * U),
            3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(1 / 2 : ℝ)) * (X : ℝ) ^ ((3 + γ) / 6) =
            3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (∑ m ∈ Icc 1 (U * U), (m : ℝ) ^ (-(1 / 2 : ℝ))) *
              (X : ℝ) ^ ((3 + γ) / 6) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_half (by positivity)) (by positivity)
      · have hfac : ∑ m ∈ Icc 1 (U * U),
            cγ ^ (-(1 / 6 : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6) =
            cγ ^ (-(1 / 6 : ℝ)) * (∑ m ∈ Icc 1 (U * U), (m : ℝ) ^ (-(1 : ℝ))) *
              (X : ℝ) ^ ((6 - γ) / 6) := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hfac]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_inv (by positivity)) (by positivity)
    refine hle1.trans ?_
    have hsplit : ∑ h ∈ Icc 1 H, 3 * (Real.log (X : ℝ) + 1) *
        (1300 * (3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (2 * (X : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((3 + γ) / 6) +
          cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((6 - γ) / 6))) =
        3900 * (Real.log (X : ℝ) + 1) *
          (6 * (∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6) +
           cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (∑ _h ∈ Icc 1 H, (1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hA : ∑ h ∈ Icc 1 H, 3 * (h : ℝ) ^ ((1 : ℝ) / 6) * (2 * (X : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((3 + γ) / 6) =
          6 * (∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hB : ∑ _h ∈ Icc 1 H, cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((6 - γ) / 6) =
          cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (∑ _h ∈ Icc 1 H, (1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hA, hB]; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine add_le_add ?_ ?_
    · calc 6 * (∑ h ∈ Icc 1 H, (h : ℝ) ^ ((1 : ℝ) / 6)) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6)
          ≤ 6 * (X : ℝ) ^ ((7 : ℝ) / 165) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hh_16 (by norm_num)) (by positivity)) (by positivity)
        _ = 6 * ((X : ℝ) ^ ((7 : ℝ) / 165) * (X : ℝ) ^ ((1 : ℝ) / 6) * (X : ℝ) ^ ((3 + γ) / 6)) := by ring
        _ ≤ 6 * (X : ℝ) ^ ((9 : ℝ) / 10) := mul_le_mul_of_nonneg_left hexpA (by norm_num)
    · calc cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (∑ _h ∈ Icc 1 H, (1 : ℝ)) * (X : ℝ) ^ ((6 - γ) / 6)
          ≤ cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((6 - γ) / 6) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hh_1 (by positivity)) (by positivity)
        _ = cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * ((X : ℝ) ^ ((2 : ℝ) / 55) * (X : ℝ) ^ ((6 - γ) / 6)) := by
            ring
        _ ≤ cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hexpB (by positivity)
  refine hsum_step.trans ?_
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) + 1 := by linarith
  have hsq : (Real.log (X : ℝ) + 1) ≤ (Real.log (X : ℝ) + 1) ^ 2 := by nlinarith
  have hX910_nn : 0 ≤ (X : ℝ) ^ ((9 : ℝ) / 10) := by positivity
  have hcγ_nn : 0 ≤ cγ ^ (-(1 / 6 : ℝ)) := by positivity
  have h1 : 3900 * (Real.log (X : ℝ) + 1) * (6 * (X : ℝ) ^ ((9 : ℝ) / 10) +
      cγ ^ (-(1 / 6 : ℝ)) * (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((9 : ℝ) / 10)) ≤
      3900 * (Real.log (X : ℝ) + 1) ^ 2 * (6 + cγ ^ (-(1 / 6 : ℝ))) * (X : ℝ) ^ ((9 : ℝ) / 10) := by
    nlinarith [mul_nonneg hX910_nn hcγ_nn, mul_nonneg (show 0 ≤ Real.log (X : ℝ) + 1 by linarith) hX910_nn]
  have h2 : 3900 * (6 + cγ ^ (-(1 / 6 : ℝ))) ≤ 24000 * (1 + cγ ^ (-(1 / 6 : ℝ))) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg (sq_nonneg (Real.log (X : ℝ) + 1)) hX910_nn)
  linarith

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
